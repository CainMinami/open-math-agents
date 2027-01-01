import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Proof of R1.H1 (Stratum 1 and Stratum 2 of both1)
-- Credit: @pokemonlover1234
--
-- Proves Stratum 1 (r(b) = 2 or r(c) = 2) and Stratum 2 (max(b) = 2 or max(c) = 2) via the Stage A unified HasFacesState engine.

namespace OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma multiset_count_map_eq_card_filter {α β : Type*} [DecidableEq β]
    (s : Multiset α) (f : α → β) (k : β) :
    (s.map f).count k = (s.filter (fun a => f a = k)).card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    by_cases h : f a = k
    · simp [h, ih]
    · simp [h, Ne.symm h, ih]

private lemma multiset_div_gcd {s : Multiset ℕ} {g : ℕ} (_hg : 0 < g) (hdvd : ∀ x ∈ s, g ∣ x) :
    (s.map (· / g)).map (g * ·) = s ∧ (s.map (· / g)).sum * g = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : g ∣ a := hdvd a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => hdvd x (Multiset.mem_cons_of_mem hx))
    refine ⟨?_, ?_⟩
    · simp only [Multiset.map_cons, ht.1, Nat.mul_div_cancel' ha]
    · simp only [Multiset.map_cons, Multiset.sum_cons, Nat.add_mul, ht.2, Nat.div_mul_cancel ha]

private lemma multiset_min_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, x ≤ y := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmin⟩
      by_cases ham : a ≤ m
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans ham (hmin y hyt)
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt

private lemma multiset_max_exists {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ x ∈ s, ∀ y ∈ s, y ≤ x := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun y hy => by simp at hy; omega⟩
    · rcases ih ht with ⟨m, hm, hmax⟩
      by_cases hma : m ≤ a
      · refine ⟨a, Multiset.mem_cons_self _ _, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans (hmax y hyt) hma
      · refine ⟨m, Multiset.mem_cons_of_mem hm, fun y hy => ?_⟩
        rcases Multiset.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hmax y hyt

private lemma multiset_sum_ge_mul_card {s : Multiset ℕ} {m : ℕ} (h : ∀ x ∈ s, m ≤ x) :
    s.card * m ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have ht := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.sum_cons, Nat.add_mul, one_mul]; omega

private lemma multiset_gcd_pos {s : Multiset ℕ} (hs : s ≠ 0) (hpos : ∀ x ∈ s, 0 < x) :
    0 < s.gcd := by
  rcases Multiset.exists_mem_of_ne_zero hs with ⟨x, hx⟩
  by_contra h0
  have hg0 : s.gcd = 0 := by omega
  have hx0 : x = 0 := by
    have := Multiset.gcd_dvd hx
    rw [hg0] at this; exact zero_dvd_iff.mp this
  exact (hpos x hx).ne' hx0

private lemma multiset_min_le_gap {d : ℕ} {b c : Multiset ℕ} {x : ℕ}
    (hb2 : 2 ≤ b.card) (hc2 : 2 ≤ c.card)
    (hbsum : b.sum = d) (hcsum : c.sum = d) (hle : b.card + c.card - 1 ≤ d)
    (hxb : ∀ y ∈ b, x ≤ y) (hxc : ∀ y ∈ c, x ≤ y) :
    x ≤ d + 2 - (b.card + c.card) := by
  have h1 : b.card * x ≤ d := hbsum ▸ multiset_sum_ge_mul_card hxb
  have h2 : c.card * x ≤ d := hcsum ▸ multiset_sum_ge_mul_card hxc
  have h3 : (b.card + c.card) * x ≤ 2 * d := by rw [Nat.add_mul]; omega
  set u := b.card + c.card
  set f := d + 2 - u
  have hu4 : 4 ≤ u := by omega
  have hf1 : 1 ≤ f := by omega
  have hd_eq : d = u + f - 2 := by omega
  by_contra hgt
  have hxf : f + 1 ≤ x := by omega
  have hmul : u * (f + 1) ≤ u * x := Nat.mul_le_mul_left u hxf
  have hbound2 : u * (f + 1) + 4 ≤ 2 * u + 2 * f := by omega
  zify at hu4 hf1 hbound2
  nlinarith

private lemma multiset_gcd_eq_one_of_mem_one {s : Multiset ℕ} (h1 : 1 ∈ s) : s.gcd = 1 :=
  Nat.eq_one_of_dvd_one (Multiset.gcd_dvd h1)

private lemma multiset_ne_zero_of_mem {s : Multiset ℕ} {a : ℕ} (h : a ∈ s) : s ≠ 0 := by
  rintro rfl; simp at h

private lemma multiset_add_singleton (s : Multiset ℕ) (a : ℕ) : s + {a} = a ::ₘ s := by
  rw [add_comm]; rfl

private lemma multiset_cons_add_singleton (a b : ℕ) (s : Multiset ℕ) :
    (a ::ₘ s) + {b} = (b ::ₘ s) + {a} := by
  rw [multiset_add_singleton, multiset_add_singleton, Multiset.cons_swap]

private lemma erase_mem_swap {s : Multiset ℕ} {a b : ℕ} (ha : a ∈ s) (hb : b ∈ s.erase a) :
    a ∈ s.erase b := by
  by_cases hab : a = b
  · subst hab; exact hb
  · exact (Multiset.mem_erase_of_ne hab).mpr ha

private lemma multiset_coe_cons_eq {α : Type*} (a : α) (l : List α) :
    ((a :: l : List α) : Multiset α) = a ::ₘ (l : Multiset α) := rfl

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2, 3}`. -/
private lemma multiset_card_sum_123 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle3 : ∀ x ∈ m, x ≤ 3) :
    m.card = m.count 1 + m.count 2 + m.count 3 ∧
    m.sum = m.count 1 + 2 * m.count 2 + 3 * m.count 3 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hxpos : 0 < x := hpos x (Multiset.mem_cons_self _ _)
    have hxle : x ≤ 3 := hle3 x (Multiset.mem_cons_self _ _)
    have ⟨hcard, hsum⟩ := ih (fun y hy => hpos y (Multiset.mem_cons_of_mem hy))
      (fun y hy => hle3 y (Multiset.mem_cons_of_mem hy))
    have hx123 : x = 1 ∨ x = 2 ∨ x = 3 := by omega
    rcases hx123 with rfl | rfl | rfl <;>
      simp <;> omega

/-- Cardinality and sum decomposition for a multiset supported on `{1, 2}`. -/
private lemma multiset_card_sum_12 {m : Multiset ℕ}
    (hpos : ∀ x ∈ m, 0 < x) (hle2 : ∀ x ∈ m, x ≤ 2) :
    m.card = m.count 1 + m.count 2 ∧
    m.sum = m.count 1 + 2 * m.count 2 := by
  have ⟨hc, hs⟩ := multiset_card_sum_123 hpos (fun x hx => le_trans (hle2 x hx) (by omega))
  have hc3 : m.count 3 = 0 := Multiset.count_eq_zero.mpr (fun h => by have := hle2 3 h; omega)
  omega

private lemma list_length_mul_le_sum {L : List ℕ} {a : ℕ} (h : ∀ x ∈ L, a ≤ x) :
    L.length * a ≤ L.sum := by
  induction L with
  | nil => simp
  | cons x t ih =>
    have hx := h x List.mem_cons_self
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp [Nat.succ_mul]; omega

private def maxGapOk (G : ℕ) (L : List ℕ) : Prop :=
  ∀ i (hi : i + 1 < L.length), L[i + 1] ≤ L[i] + G

private def minSum (L : List ℕ) (k : ℕ) : ℕ := (L.take k).sum

private def maxSum (L : List ℕ) (k : ℕ) : ℕ := (L.drop (L.length - k)).sum

private lemma list_getElem_mono_of_pairwise {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) : L[i] ≤ L[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hsort i j (by omega) hj hlt

private lemma sum_finset_take {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    (Finset.univ.filter (fun i : Fin L.length => i.val < k)).sum (fun i => L[i.val]) = minSum L k := by
  classical
  induction L generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp [minSum]
  | cons a t ih =>
    cases k with
    | zero => simp [minSum]
    | succ k' =>
      have hk' : k' ≤ t.length := by simpa using hk
      have hih : (Finset.univ.filter (fun i : Fin t.length => i.val < k')).sum (fun i => t[i.val]) =
          (t.take k').sum := by
        simpa [minSum] using ih hk'
      rw [minSum, List.take_succ_cons, List.sum_cons, ← hih]
      have h0 : (0 : Fin (a :: t).length) ∈
          Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1) := by simp
      rw [← Finset.add_sum_erase _ (fun i : Fin (a :: t).length => (a :: t)[i.val]) h0]
      congr 1
      let e : Fin t.length ↪ Fin (a :: t).length :=
        ⟨Fin.succ, Fin.succ_injective _⟩
      have heq : (Finset.univ.filter (fun i : Fin (a :: t).length => i.val < k' + 1)).erase 0 =
          (Finset.univ.filter (fun i : Fin t.length => i.val < k')).map e := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨hx0, hxk⟩
          cases x using Fin.cases with
          | zero => exact absurd rfl hx0
          | succ j => exact ⟨j, by simpa using hxk, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
      rw [heq, Finset.sum_map]
      rfl

private lemma sum_finset_drop {L : List ℕ} {k : ℕ} (hk : k ≤ L.length) :
    (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)).sum (fun i => L[i.val]) =
      maxSum L k := by
  classical
  have hcomp : (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k)) ∪
      (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin L.length => i.val < L.length - k))
      (Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have htot : (Finset.univ : Finset (Fin L.length)).sum (fun i => L[i.val]) = L.sum := by
    have h1 := sum_finset_take (L := L) (k := L.length) le_rfl
    have h2 : Finset.univ.filter (fun i : Fin L.length => i.val < L.length) = Finset.univ := by
      ext i; simp
    rw [h2, minSum, List.take_length] at h1; exact h1
  have hsum := Finset.sum_union hdisj (f := fun i : Fin L.length => L[i.val])
  rw [hcomp, htot, sum_finset_take (by omega : L.length - k ≤ L.length)] at hsum
  have htd := congrArg List.sum (List.take_append_drop (L.length - k) L)
  rw [List.sum_append] at htd
  rw [minSum] at hsum; rw [maxSum]; omega

private lemma finset_card_take {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' ≤ n := by omega
      have h0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1) := by simp
      rw [← Finset.card_erase_add_one h0]
      let e : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
      have heq : (Finset.univ.filter (fun i : Fin (n + 1) => i.val < k' + 1)).erase 0 =
          (Finset.univ.filter (fun i : Fin n => i.val < k')).map e := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · rintro ⟨hx0, hxk⟩
          cases x using Fin.cases with
          | zero => exact absurd rfl hx0
          | succ j => exact ⟨j, by simpa using hxk, rfl⟩
        · rintro ⟨j, hjk, rfl⟩
          exact ⟨Fin.succ_ne_zero j, by simpa using hjk⟩
      rw [heq, Finset.card_map, ih hk']

private lemma finset_card_drop {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)).card = k := by
  have hcomp : (Finset.univ.filter (fun i : Fin n => i.val < n - k)) ∪
      (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) = Finset.univ := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n => i.val < n - k))
      (Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have h := Finset.card_union_of_disjoint hdisj
  rw [hcomp, Finset.card_univ, Fintype.card_fin, finset_card_take (by omega : n - k ≤ n)] at h
  omega

private lemma finset_exists_adj_step {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n)) (hcard : S.card = k)
    (hne : S ≠ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val)) :
    ∃ (i : Fin n) (hi : i.val + 1 < n), i ∈ S ∧ ⟨i.val + 1, hi⟩ ∉ S := by
  by_contra hall
  push Not at hall
  have hup : ∀ i : Fin n, i ∈ S → ∀ j : Fin n, i.val ≤ j.val → j ∈ S := by
    intro i hi j hij
    obtain ⟨d, hd⟩ : ∃ d, j.val = i.val + d := ⟨j.val - i.val, by omega⟩
    induction d generalizing j with
    | zero =>
      have : j = i := Fin.ext (by omega)
      exact this ▸ hi
    | succ d ih =>
      have hlt : i.val + d < n := by omega
      have hprev : (⟨i.val + d, hlt⟩ : Fin n) ∈ S := ih ⟨i.val + d, hlt⟩ (Nat.le_add_right _ _) rfl
      have hnext := hall ⟨i.val + d, hlt⟩ (by dsimp; omega) hprev
      have : j = ⟨i.val + d + 1, by omega⟩ := Fin.ext (by omega)
      exact this ▸ hnext
  have hsub : S ⊆ Finset.univ.filter (fun i : Fin n => n - k ≤ i.val) := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hlt
    push Not at hlt
    have hge : Finset.univ.filter (fun j : Fin n => i.val ≤ j.val) ⊆ S := by
      intro j hj; exact hup i hi j (Finset.mem_filter.mp hj).2
    have hc1 := Finset.card_le_card hge
    have hc2 : (Finset.univ.filter (fun j : Fin n => i.val ≤ j.val)).card = n - i.val := by
      have := finset_card_drop (n := n) (k := n - i.val) (by omega)
      have heq : n - (n - i.val) = i.val := by omega
      rwa [heq] at this
    rw [hc2, hcard] at hc1; omega
  exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [finset_card_drop hk, hcard]))

private lemma multiset_split_of_finset {L : List ℕ} (S : Finset (Fin L.length)) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = S.card ∧ s₁.sum = S.sum (fun i => L[i.val]) := by
  classical
  let s₁ : Multiset ℕ := S.val.map (fun i => L[i.val])
  let s₂ : Multiset ℕ := (Finset.univ \ S).val.map (fun i => L[i.val])
  refine ⟨s₁, s₂, ?_, ?_, ?_⟩
  · have hval : S.val + (Finset.univ \ S).val = (Finset.univ : Finset (Fin L.length)).val := by
      have hu : S.disjUnion (Finset.univ \ S) Finset.disjoint_sdiff = Finset.univ := by
        rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
      exact congrArg Finset.val hu
    have hmap : s₁ + s₂ = ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) := by
      dsimp only [s₁, s₂]; rw [← Multiset.map_add, hval]
    rw [hmap]
    have hfl : ((Finset.univ : Finset (Fin L.length)).val).map (fun i => L[i.val]) = (L : Multiset ℕ) := by
      have h1 : (Finset.univ : Finset (Fin L.length)).val = (List.finRange L.length : Multiset (Fin L.length)) := by
        simp [Fin.univ_def]
      have hmap_eq : (List.finRange L.length).map (fun i => L[i.val]) = L := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp
      rw [h1, Multiset.map_coe, hmap_eq]
    exact hfl.symm
  · simp [s₁]
  · rfl

private lemma discrete_ivt_sorted {L : List ℕ} (_hsort : L.Pairwise (· ≤ ·))
    {G k A B : ℕ} (hgap : maxGapOk G L) (hk : k ≤ L.length) (hAB : A ≤ B)
    (hmin_le : minSum L k ≤ B) (hmax_ge : A ≤ maxSum L k)
    (hstep : A ≤ minSum L k ∨ maxSum L k ≤ B ∨ G ≤ B - A + 1) :
    ∃ s₁ s₂ : Multiset ℕ, (L : Multiset ℕ) = s₁ + s₂ ∧
      s₁.card = k ∧ A ≤ s₁.sum ∧ s₁.sum ≤ B := by
  classical
  rcases hstep with hlo | hhi | hG
  · let S := Finset.univ.filter (fun i : Fin L.length => i.val < k)
    rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_take hk], by rw [hsum, sum_finset_take hk]; exact hlo,
      by rw [hsum, sum_finset_take hk]; exact hmin_le⟩
  · let S := Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val)
    rcases multiset_split_of_finset (L := L) S with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, finset_card_drop hk], by rw [hsum, sum_finset_drop hk]; exact hmax_ge,
      by rw [hsum, sum_finset_drop hk]; exact hhi⟩
  · have hwalk : ∀ (rem : ℕ) (S : Finset (Fin L.length)),
        S.card = k → S.sum (fun i => L[i.val]) ≤ B →
        k * L.length - S.sum (fun i => i.val) ≤ rem →
        ∃ T : Finset (Fin L.length), T.card = k ∧
          A ≤ T.sum (fun i => L[i.val]) ∧ T.sum (fun i => L[i.val]) ≤ B := by
      intro rem
      induction rem with
      | zero =>
        intro S hcard hle hrem
        have hSmax : S.sum (fun i => i.val) < k * L.length ∨ k = 0 := by
          by_cases hk0 : k = 0
          · exact Or.inr hk0
          · left
            have : S.sum (fun i => i.val) < S.sum (fun _ => L.length) :=
              Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) (fun i _ => i.isLt)
            simpa [hcard] using this
        rcases hSmax with hlt | rfl
        · omega
        · have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
          subst hS0
          have hA0 : A = 0 := by
            have := hmax_ge; simp [maxSum] at this; omega
          exact ⟨∅, rfl, by simp [hA0], by simp⟩
      | succ rem ih =>
        intro S hcard hle hrem
        by_cases hge : A ≤ S.sum (fun i => L[i.val])
        · exact ⟨S, hcard, hge, hle⟩
        · have hne : S ≠ Finset.univ.filter (fun i : Fin L.length => L.length - k ≤ i.val) := by
            intro heq; rw [heq, sum_finset_drop hk] at hge; exact hge hmax_ge
          rcases finset_exists_adj_step hk S hcard hne with ⟨i, hi, hi_in, hj_not⟩
          let j : Fin L.length := ⟨i.val + 1, hi⟩
          let S' := insert j (S.erase i)
          have hj_ne_i : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp [j] at this; omega
          have hj_not_er : j ∉ S.erase i := fun h => hj_not (Finset.mem_of_mem_erase h)
          have hcard' : S'.card = k := by
            rw [Finset.card_insert_of_notMem hj_not_er, Finset.card_erase_of_mem hi_in, hcard]
            have : 0 < k := by rw [← hcard]; exact Finset.card_pos.mpr ⟨i, hi_in⟩
            omega
          have hsum_er : (S.erase i).sum (fun x => L[x.val]) + L[i.val] = S.sum (fun x => L[x.val]) :=
            Finset.sum_erase_add S (fun x => L[x.val]) hi_in
          have hsum' : S'.sum (fun x => L[x.val]) = (S.erase i).sum (fun x => L[x.val]) + L[i.val + 1] := by
            rw [Finset.sum_insert hj_not_er]; dsimp [j]; omega
          have hgap_ij : L[i.val + 1] ≤ L[i.val] + G := hgap i.val hi
          have hle' : S'.sum (fun x => L[x.val]) ≤ B := by omega
          have hidx_er : (S.erase i).sum (fun x => x.val) + i.val = S.sum (fun x => x.val) :=
            Finset.sum_erase_add S (fun x => x.val) hi_in
          have hidx' : S'.sum (fun x => x.val) = S.sum (fun x => x.val) + 1 := by
            rw [Finset.sum_insert hj_not_er]; dsimp [j]; omega
          have hlt_tot : S.sum (fun x => x.val) < k * L.length := by
            have : S.sum (fun x => x.val) < S.sum (fun _ => L.length) :=
              Finset.sum_lt_sum_of_nonempty ⟨i, hi_in⟩ (fun x _ => x.isLt)
            simpa [hcard] using this
          exact ih S' hcard' hle' (by omega)
    let S0 := Finset.univ.filter (fun i : Fin L.length => i.val < k)
    rcases hwalk (k * L.length) S0 (finset_card_take hk) (by rw [sum_finset_take hk]; exact hmin_le) (by omega)
      with ⟨T, hTcard, hTge, hTle⟩
    rcases multiset_split_of_finset (L := L) T with ⟨s₁, s₂, hsp, hcard, hsum⟩
    exact ⟨s₁, s₂, hsp, by rw [hcard, hTcard], by rw [hsum]; exact hTge, by rw [hsum]; exact hTle⟩

/-- Any sorted ascending list `L` of positive integers with `∀ x ∈ L, x ≤ M` has consecutive gap `≤ M - 1`. -/
private lemma maxGapOk_of_pos_le {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) {M : ℕ}
    (hle : ∀ x ∈ L, x ≤ M) : maxGapOk (M - 1) L := by
  intro i hi
  have h1 : 1 ≤ L[i] := hpos _ (List.getElem_mem (by omega))
  have h2 : L[i + 1] ≤ M := hle _ (List.getElem_mem hi)
  omega

private lemma minSum_add_maxSum_compl (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k + maxSum L (L.length - k) = L.sum := by
  rw [minSum, maxSum, show L.length - (L.length - k) = k by omega,
    ← List.sum_append, List.take_append_drop]

private lemma minSum_le_maxSum {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    minSum L k ≤ maxSum L k := by
  have h1 : minSum L k = ((List.finRange k).map (fun i : Fin k => L[i.val]'(by omega))).sum := by
    rw [minSum]
    have ht : L.take k = (List.finRange k).map (fun i : Fin k => L[i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_take, Nat.min_eq_left hk]
      · intro i h1 h2; simp
    rw [ht]
  have h2 : maxSum L k = ((List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega))).sum := by
    rw [maxSum]
    have hd : L.drop (L.length - k) = (List.finRange k).map (fun i : Fin k => L[L.length - k + i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [List.length_drop]; omega
      · intro i h1 h2; simp
    rw [hd]
  rw [h1, h2]
  have hsum_le : ∀ {α : Type} (l : List α) (f g : α → ℕ),
      (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
    intro α l f g hfg
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      have ha := hfg a (by simp)
      have ht := ih (fun x hx => hfg x (by simp [hx]))
      omega
  exact hsum_le (List.finRange k) _ _ (fun i _ => by
    have hi := i.isLt
    exact list_getElem_mono_of_pairwise hsort (by omega) (by omega))

private lemma list_sum_ge_len_of_pos {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    have ha := hpos a (by simp)
    have ht := ih (fun x hx => hpos x (by simp [hx]))
    omega

private lemma maxSum_ge_k {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x) {k : ℕ} (hk : k ≤ L.length) :
    k ≤ maxSum L k := by
  have h := list_sum_ge_len_of_pos (L := L.drop (L.length - k))
    (fun x hx => hpos x (List.mem_of_mem_drop hx))
  rw [List.length_drop] at h; rw [maxSum]; omega

private lemma mul_minSum_le {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    L.length * minSum L k ≤ k * L.sum := by
  by_cases hk0 : k = 0
  · subst hk0; simp [minSum]
  · by_cases hkl : k = L.length
    · subst hkl; simp [minSum]
    · set A := L.take k
      set B := L.drop k
      have hAlen : A.length = k := by simp [A, List.length_take, Nat.min_eq_left hk]
      have hBlen : B.length = L.length - k := by simp [B, List.length_drop]
      have hAB : A.sum + B.sum = L.sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hle : ∀ a ∈ A, ∀ b ∈ B, a ≤ b := by
        intro a ha b hb
        rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
        rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
        have h1 : A[i] = L[i]'(by omega) := List.getElem_take
        have h2 : B[j] = L[k + j]'(by omega) := List.getElem_drop
        rw [h1, h2]
        exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
      have hmid : L[k - 1]'(by omega) ∈ A ∧ (∀ a ∈ A, a ≤ L[k - 1]'(by omega)) ∧
          (∀ b ∈ B, L[k - 1]'(by omega) ≤ b) := by
        refine ⟨?_, ?_, ?_⟩
        · have : A[k - 1]'(by omega) = L[k - 1]'(by omega) := List.getElem_take
          rw [← this]; exact List.getElem_mem (by omega)
        · intro a ha
          rcases List.getElem_of_mem ha with ⟨i, hi, rfl⟩
          rw [List.getElem_take]
          exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
        · intro b hb
          rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
          rw [List.getElem_drop]
          exact list_getElem_mono_of_pairwise hsort (by omega) (by omega)
      have hlist_le : ∀ (l : List ℕ) (m : ℕ), (∀ x ∈ l, x ≤ m) → l.sum ≤ l.length * m := by
        intro l m hm; induction l with
        | nil => simp
        | cons x t ih =>
          simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
          have := hm x (by simp); have := ih (fun y hy => hm y (by simp [hy])); omega
      have hlist_ge : ∀ (l : List ℕ) (m : ℕ), (∀ x ∈ l, m ≤ x) → l.length * m ≤ l.sum := by
        intro l m hm; induction l with
        | nil => simp
        | cons x t ih =>
          simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
          have := hm x (by simp); have := ih (fun y hy => hm y (by simp [hy])); omega
      have hA_le := hlist_le A (L[k - 1]'(by omega)) hmid.2.1
      have hB_ge := hlist_ge B (L[k - 1]'(by omega)) hmid.2.2
      rw [hAlen] at hA_le; rw [hBlen] at hB_ge
      have hcross : (L.length - k) * A.sum ≤ k * B.sum := by
        calc (L.length - k) * A.sum
            ≤ (L.length - k) * (k * L[k - 1]'(by omega)) := Nat.mul_le_mul_left _ hA_le
          _ = k * ((L.length - k) * L[k - 1]'(by omega)) := by ring
          _ ≤ k * B.sum := Nat.mul_le_mul_left _ hB_ge
      have hlen : L.length = (L.length - k) + k := by omega
      change L.length * A.sum ≤ k * L.sum
      calc L.length * A.sum
          = (L.length - k + k) * A.sum := by rw [← hlen]
        _ = (L.length - k) * A.sum + k * A.sum := Nat.add_mul _ _ _
        _ ≤ k * B.sum + k * A.sum := Nat.add_le_add_right hcross _
        _ = k * (A.sum + B.sum) := by ring
        _ = k * L.sum := by rw [hAB]

private lemma mul_maxSum_ge {L : List ℕ} (hsort : L.Pairwise (· ≤ ·)) {k : ℕ} (hk : k ≤ L.length) :
    k * L.sum ≤ L.length * maxSum L k := by
  have h1 := mul_minSum_le hsort (show L.length - k ≤ L.length by omega)
  have h2 := minSum_add_maxSum_compl L (show L.length - k ≤ L.length by omega)
  rw [show L.length - (L.length - k) = k by omega] at h2
  have hlen : L.length = (L.length - k) + k := by omega
  nlinarith only [h1, h2, hlen]

/-- Tail mean bound for sorted ascending list `L` with `L[0] ≤ 2` and `k < L.length`. -/
private lemma tail_mul_maxSum_ge_le2 {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k < L.length) (h0 : L[0]'(by omega) ≤ 2) :
    k * (L.sum - 2) ≤ (L.length - 1) * maxSum L k := by
  cases L with
  | nil => simp at hk
  | cons a t =>
    have ha : a ≤ 2 := by simpa using h0
    have hk' : k ≤ t.length := by simpa using Nat.lt_succ_iff.mp hk
    have ht_sort : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have hmax : maxSum (a :: t) k = maxSum t k := by
      rw [maxSum, maxSum, List.length_cons]
      have hpos : t.length + 1 - k = (t.length - k) + 1 := by omega
      rw [hpos, List.drop_succ_cons]
    rw [hmax]
    have h1 := mul_maxSum_ge ht_sort hk'
    simp only [List.length_cons, List.sum_cons, Nat.add_sub_cancel]
    have hsub : a + t.sum - 2 ≤ t.sum := by omega
    exact le_trans (Nat.mul_le_mul_left k hsub) h1

/-- If a sorted ascending list of positive integers has `L.length < L.sum`, then its top `k ≥ 1`
    elements sum to at least `k + 1`. -/
private lemma maxSum_ge_add_one {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) (hgt : L.length < L.sum) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ L.length) :
    k + 1 ≤ maxSum L k := by
  have hne : L ≠ [] := by intro h; subst h; simp at hk1 hk; omega
  have hlast_ge2 : 2 ≤ L[L.length - 1]'(by omega) := by
    by_contra hle1
    have hall1 : ∀ x ∈ L, x ≤ 1 := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      have := list_getElem_mono_of_pairwise hsort (show i ≤ L.length - 1 by omega) (by omega)
      omega
    have hsum_le : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 1) → l.sum ≤ l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons]
        have := hl a (by simp)
        have := ih (fun x hx => hl x (by simp [hx]))
        omega
    have := hsum_le L hall1
    omega
  have hdrop : L.drop (L.length - k) =
      (L.drop (L.length - k)).dropLast ++ [L[L.length - 1]'(by omega)] := by
    have hdne : L.drop (L.length - k) ≠ [] := by
      intro h; have := congrArg List.length h; simp [List.length_drop] at this; omega
    have hlast : (L.drop (L.length - k)).getLast hdne = L[L.length - 1]'(by omega) := by
      rw [List.getLast_eq_getElem]
      simp only [List.getElem_drop, List.length_drop]
      congr 1; omega
    rw [← hlast, List.dropLast_append_getLast hdne]
  have hdl_len : ((L.drop (L.length - k)).dropLast).length = k - 1 := by
    rw [List.length_dropLast, List.length_drop]; omega
  have hdl_ge : k - 1 ≤ ((L.drop (L.length - k)).dropLast).sum := by
    have hpos_dl : ∀ x ∈ (L.drop (L.length - k)).dropLast, 1 ≤ x := fun x hx =>
      hpos x (List.mem_of_mem_drop (List.mem_of_mem_dropLast hx))
    have hsum_ge : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → l.length ≤ l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons]
        have := hl a (by simp)
        have := ih (fun x hx => hl x (by simp [hx]))
        omega
    have := hsum_ge _ hpos_dl
    omega
  rw [maxSum, hdrop, List.sum_append, List.sum_singleton]
  omega

/-- Weak upper bound on `minSum L r`: either `minSum L r ≤ r`, or every element in the top
    `L.length - r` entries is `≥ 2`, giving `minSum L r + 2 * (L.length - r) ≤ L.sum`. -/
private lemma minSum_upper_weak {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) {r : ℕ} (hr : r ≤ L.length) :
    minSum L r ≤ r ∨ minSum L r + 2 * (L.length - r) ≤ L.sum := by
  by_cases hrl : r = L.length
  · subst hrl; right; rw [minSum, List.take_length]; omega
  have hrlt : r < L.length := by omega
  by_cases hLr : L[r]'hrlt = 1
  · left
    have htake : ∀ x ∈ L.take r, x ≤ 1 := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      rw [List.length_take, Nat.min_eq_left hr] at hi
      rw [List.getElem_take]
      have := list_getElem_mono_of_pairwise hsort (show i ≤ r by omega) hrlt
      omega
    have hsum_le : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 1) → l.sum ≤ l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons]
        have := hl a (by simp)
        have := ih (fun x hx => hl x (by simp [hx]))
        omega
    have := hsum_le (L.take r) htake
    rw [List.length_take, Nat.min_eq_left hr] at this
    exact this
  · right
    have hLr2 : 2 ≤ L[r]'hrlt := by
      have := hpos _ (List.getElem_mem hrlt); omega
    have hdrop2 : ∀ x ∈ L.drop r, 2 ≤ x := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      rw [List.length_drop] at hi
      rw [List.getElem_drop]
      have := list_getElem_mono_of_pairwise hsort (show r ≤ r + i by omega) (by omega)
      omega
    have hsum2 : ∀ (l : List ℕ), (∀ x ∈ l, 2 ≤ x) → 2 * l.length ≤ l.sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons]
        have := hl a (by simp)
        have := ih (fun x hx => hl x (by simp [hx]))
        omega
    have hge := hsum2 (L.drop r) hdrop2
    rw [List.length_drop] at hge
    have hsplit := congrArg List.sum (List.take_append_drop r L)
    rw [List.sum_append] at hsplit
    rw [minSum]; omega

/-- Unified 2-tail upper dichotomy for any sorted ascending list `L` of positive integers:
    for `1 ≤ r < L.length`, either `minSum L r ≤ 2 * r` or
    `minSum L r + 2 * (L.length - r) + 1 ≤ L.sum`. -/
private lemma minSum_upper_dichotomy_ge1 {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    (hpos : ∀ x ∈ L, 1 ≤ x) {r : ℕ} (_hr1 : 1 ≤ r) (hr : r < L.length) :
    minSum L r ≤ 2 * r ∨ minSum L r + 2 * (L.length - r) + 1 ≤ L.sum := by
  by_cases hLr : L[r]'hr = 1
  · left
    have htake : ∀ x ∈ L.take r, x ≤ 1 := by
      intro x hx
      rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
      rw [List.length_take, Nat.min_eq_left (by omega)] at hi
      rw [List.getElem_take]
      have := list_getElem_mono_of_pairwise hsort (show i ≤ r by omega) hr
      omega
    have hsum_le : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 1) → l.sum ≤ l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.sum_cons, List.length_cons]
        have := hl a (by simp)
        have := ih (fun x hx => hl x (by simp [hx]))
        omega
    have := hsum_le (L.take r) htake
    rw [List.length_take, Nat.min_eq_left (by omega)] at this
    rw [minSum]; omega
  · have hLr2 : 2 ≤ L[r]'hr := by have := hpos _ (List.getElem_mem hr); omega
    by_cases hall2 : ∀ x ∈ L.drop r, x ≤ 2
    · left
      have hLr_le2 : L[r]'hr ≤ 2 := hall2 _ (by
        have hmem : L[r]'hr = (L.drop r)[0]'(by simp [List.length_drop]; omega) := by simp
        rw [hmem]; exact List.getElem_mem _)
      have htake2 : ∀ x ∈ L.take r, x ≤ 2 := by
        intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        rw [List.length_take, Nat.min_eq_left (by omega)] at hi
        rw [List.getElem_take]
        have := list_getElem_mono_of_pairwise hsort (show i ≤ r by omega) hr
        omega
      have hsum2 : ∀ (l : List ℕ), (∀ x ∈ l, x ≤ 2) → l.sum ≤ 2 * l.length := by
        intro l hl
        induction l with
        | nil => simp
        | cons b s ih =>
          simp only [List.sum_cons, List.length_cons]
          have := hl b (by simp)
          have := ih (fun x hx => hl x (by simp [hx]))
          omega
      have hle := hsum2 (L.take r) htake2
      rw [List.length_take, Nat.min_eq_left (by omega)] at hle
      exact hle
    · right
      push Not at hall2
      rcases hall2 with ⟨y, hy_drop, hy3⟩
      have hdrop2 : ∀ x ∈ L.drop r, 2 ≤ x := by
        intro x hx
        rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
        rw [List.length_drop] at hi
        rw [List.getElem_drop]
        have := list_getElem_mono_of_pairwise hsort (show r ≤ r + i by omega) (by omega)
        omega
      have hsum_strict : ∀ (l : List ℕ), (∀ x ∈ l, 2 ≤ x) → (∃ z ∈ l, 3 ≤ z) →
          2 * l.length + 1 ≤ l.sum := by
        intro l hl ⟨z, hz, hz3⟩
        induction l with
        | nil => simp at hz
        | cons b s ih =>
          simp only [List.sum_cons, List.length_cons]
          have hb := hl b (by simp)
          have hsum2 : ∀ (m : List ℕ), (∀ x ∈ m, 2 ≤ x) → 2 * m.length ≤ m.sum := by
            intro m hm
            induction m with
            | nil => simp
            | cons c u ihu =>
              simp only [List.sum_cons, List.length_cons]
              have := hm c (by simp)
              have := ihu (fun x hx => hm x (by simp [hx]))
              omega
          rcases List.mem_cons.mp hz with rfl | hzs
          · have := hsum2 s (fun x hx => hl x (by simp [hx])); omega
          · have := ih (fun x hx => hl x (by simp [hx])) hzs; omega
      have hge := hsum_strict (L.drop r) hdrop2 ⟨y, hy_drop, by omega⟩
      rw [List.length_drop] at hge
      have hsplit := congrArg List.sum (List.take_append_drop r L)
      rw [List.sum_append] at hsplit
      rw [minSum]; omega

/-- 1D Helly theorem for 3 upward-closed predicates `P₁, P₂, P₃` and 3 downward-closed predicates
    `Q₁, Q₂, Q₃` on `[lo, hi]`. -/
private lemma helly_1d_3x3 {lo hi : ℕ} (hlohi : lo ≤ hi)
    (P₁ P₂ P₃ Q₁ Q₂ Q₃ : ℕ → Prop)
    (hP_hi : P₁ hi ∧ P₂ hi ∧ P₃ hi)
    (hQ_lo : Q₁ lo ∧ Q₂ lo ∧ Q₃ lo)
    (hnojump : ∀ k, lo ≤ k → k < hi →
      (¬ P₁ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)) ∧
      (¬ P₂ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1)) ∧
      (¬ P₃ k → Q₁ (k + 1) ∧ Q₂ (k + 1) ∧ Q₃ (k + 1))) :
    ∃ k, lo ≤ k ∧ k ≤ hi ∧ P₁ k ∧ P₂ k ∧ P₃ k ∧ Q₁ k ∧ Q₂ k ∧ Q₃ k := by
  classical
  let P : ℕ → Prop := fun k => P₁ k ∧ P₂ k ∧ P₃ k
  have hex : ∃ n, n ≤ hi - lo ∧ P (lo + n) := ⟨hi - lo, le_rfl, by rwa [Nat.add_sub_of_le hlohi]⟩
  let n₀ := Nat.find hex
  have hn₀_spec : n₀ ≤ hi - lo ∧ P (lo + n₀) := Nat.find_spec hex
  have hk_hi : lo + n₀ ≤ hi := by omega
  by_cases hn0 : n₀ = 0
  · refine ⟨lo, le_rfl, hlohi, ?_, ?_, ?_, hQ_lo.1, hQ_lo.2.1, hQ_lo.2.2⟩
    · have := hn₀_spec.2.1; rwa [hn0, Nat.add_zero] at this
    · have := hn₀_spec.2.2.1; rwa [hn0, Nat.add_zero] at this
    · have := hn₀_spec.2.2.2; rwa [hn0, Nat.add_zero] at this
  · have hlt : n₀ - 1 < n₀ := by omega
    have hnot : ¬ (n₀ - 1 ≤ hi - lo ∧ P (lo + (n₀ - 1))) := Nat.find_min hex hlt
    have hnotP : ¬ P (lo + (n₀ - 1)) := fun h => hnot ⟨by omega, h⟩
    have hkm : lo + (n₀ - 1) + 1 = lo + n₀ := by omega
    have hnj := hnojump (lo + (n₀ - 1)) (by omega) (by omega)
    have hQ : Q₁ (lo + n₀) ∧ Q₂ (lo + n₀) ∧ Q₃ (lo + n₀) := by
      rw [← hkm]
      by_cases h1 : P₁ (lo + (n₀ - 1))
      · by_cases h2 : P₂ (lo + (n₀ - 1))
        · exact hnj.2.2 (fun h3 => hnotP ⟨h1, h2, h3⟩)
        · exact hnj.2.1 h2
      · exact hnj.1 h1
    exact ⟨lo + n₀, by omega, hk_hi, hn₀_spec.2.1, hn₀_spec.2.2.1, hn₀_spec.2.2.2,
      hQ.1, hQ.2.1, hQ.2.2⟩

/-- Strict unit increase of `maxSum` for positive lists when `k < L.length`. -/
private lemma maxSum_succ_ge_add_one {L : List ℕ} (hpos : ∀ x ∈ L, 1 ≤ x)
    {k : ℕ} (hk : k < L.length) :
    maxSum L k + 1 ≤ maxSum L (k + 1) := by
  have hi : L.length - (k + 1) < L.length := by omega
  have hdrop : L.drop (L.length - (k + 1)) =
      L[L.length - (k + 1)]'hi :: L.drop (L.length - (k + 1) + 1) :=
    List.drop_eq_getElem_cons hi
  have hidx : L.length - (k + 1) + 1 = L.length - k := by omega
  simp only [maxSum]
  rw [hdrop, hidx, List.sum_cons]
  have h1 : 1 ≤ L[L.length - (k + 1)]'hi := hpos _ (List.getElem_mem hi)
  omega

private noncomputable def orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    Finset α := by
  classical
  exact Finset.univ.filter (fun x => p.SameCycle a x)

private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) : ℕ :=
  (orbSet p a).card

private lemma mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] {p : Perm α} {a x : α} :
    x ∈ orbSet p a ↔ p.SameCycle a x := by
  classical
  simp [orbSet]

private lemma self_mem_orbSet {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    a ∈ orbSet p a :=
  mem_orbSet.mpr (SameCycle.refl p a)

private lemma orbSet_eq_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : orbSet p a = orbSet p b := by
  ext x
  simp only [mem_orbSet]
  exact ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩

private lemma orbSet_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : ¬ p.SameCycle a b) : Disjoint (orbSet p a) (orbSet p b) := by
  rw [Finset.disjoint_left]
  intro x ha hb
  exact h ((mem_orbSet.mp ha).trans (mem_orbSet.mp hb).symm)

private lemma orbSet_eq_singleton {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a = a) : orbSet p a = {a} := by
  ext x
  simp only [mem_orbSet, Finset.mem_singleton]
  exact ⟨fun hx => (hx.eq_of_left h).symm, fun hx => hx ▸ SameCycle.refl p a⟩

private lemma orbSet_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : orbSet p a = (p.cycleOf a).support := by
  classical
  ext x
  rw [mem_orbSet, mem_support_cycleOf_iff]
  exact ⟨fun hx => ⟨hx, mem_support.mpr h⟩, fun ⟨hx, _⟩ => hx⟩

private lemma oL_pos {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    0 < oL p a :=
  Finset.card_pos.mpr ⟨a, self_mem_orbSet p a⟩

private lemma oL_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p a = 1 ↔ p a = a := by
  classical
  constructor
  · intro h1
    by_contra hne
    have hcyc : (p.cycleOf a).IsCycle := isCycle_cycleOf p hne
    have h2 : 2 ≤ (p.cycleOf a).support.card := hcyc.two_le_card_support
    rw [← orbSet_eq_support_cycleOf hne] at h2
    change 2 ≤ oL p a at h2
    omega
  · intro h
    simp [oL, orbSet_eq_singleton h]

private lemma oL_eq_card_cycleOf {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a : α} (h : p a ≠ a) : oL p a = (p.cycleOf a).support.card := by
  simp [oL, orbSet_eq_support_cycleOf h]

private lemma oL_of_sameCycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : Perm α} {a b : α} (h : p.SameCycle a b) : oL p a = oL p b := by
  simp [oL, orbSet_eq_of_sameCycle h]

private lemma oL_inv {α : Type*} [Fintype α] [DecidableEq α] (p : Perm α) (a : α) :
    oL p⁻¹ a = oL p a := by
  have horb : orbSet p⁻¹ a = orbSet p a := by
    ext x
    simp only [mem_orbSet]
    exact ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
      fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩
  simp [oL, horb]

private lemma cycleType_sum_le {d : ℕ} (p : Perm (Fin d)) : p.cycleType.sum ≤ d := by
  rw [sum_cycleType]
  simpa using Finset.card_le_univ p.support

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x :=
  p.apply_symm_apply x

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x :=
  p.symm_apply_apply x

private lemma sameCycle_of_nat_pow {α : Type*} {p : Perm α} {a b : α} {k : ℕ}
    (hk : (p ^ k) a = b) : p.SameCycle a b :=
  ⟨(k : ℤ), by simpa [zpow_natCast] using hk⟩

private lemma sameCycle_inv_iff {α : Type*} (p : Perm α) (a b : α) :
    p⁻¹.SameCycle a b ↔ p.SameCycle a b :=
  ⟨fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩,
   fun ⟨k, hk⟩ => ⟨-k, by simpa [zpow_neg] using hk⟩⟩

private lemma sameCycle_swap_mul {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (swap a b * p).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  classical
  let q : Perm α := swap a b * p
  have hstep : ∀ u : α, ∀ n : ℕ, (∀ k < n, (p ^ k) u ≠ p⁻¹ a ∧ (p ^ k) u ≠ p⁻¹ b) →
      (q ^ n) u = (p ^ n) u := by
    intro u n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hr
      have ihn : (q ^ n) u = (p ^ n) u := ih (fun k hk => hr k (Nat.lt_succ_of_lt hk))
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ihn]
      have hna : p ((p ^ n) u) ≠ a := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).1 this
      have hnb : p ((p ^ n) u) ≠ b := by
        intro h
        have := congrArg (fun z => p⁻¹ z) h
        rw [perm_inv_apply p] at this
        exact (hr n (Nat.lt_succ_self n)).2 this
      change swap a b (p ((p ^ n) u)) = p ((p ^ n) u)
      exact swap_apply_of_ne_of_ne hna hnb
  have hqa : ∀ y, p.SameCycle a y → q.SameCycle a y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) a = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) a = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) a ≠ p⁻¹ a ∧ (p ^ k) a ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        have h1 : (p ^ (k + 1)) a = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) a = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) a) = (p ^ n) a := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) a = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact sameCycle_of_nat_pow h1
    exact sameCycle_of_nat_pow (by rw [hstep a n hr, hn])
  have hqab : q.SameCycle a b := by
    have hp : p.SameCycle a (p⁻¹ a) := ⟨-1, by simp⟩
    have h1 : q.SameCycle a (p⁻¹ a) := hqa (p⁻¹ a) hp
    have h2 : q (p⁻¹ a) = b := by
      change swap a b (p (p⁻¹ a)) = b
      rw [perm_apply_inv p, swap_apply_left]
    exact h1.trans ⟨1, by simpa using h2⟩
  have hqb : ∀ y, p.SameCycle b y → q.SameCycle b y := by
    intro y hy
    obtain ⟨m, hm⟩ := hy.exists_nat_pow_eq
    have hex : ∃ n : ℕ, (p ^ n) b = y := ⟨m, hm⟩
    let n := Nat.find hex
    have hn : (p ^ n) b = y := Nat.find_spec hex
    have hr : ∀ k < n, (p ^ k) b ≠ p⁻¹ a ∧ (p ^ k) b ≠ p⁻¹ b := by
      intro k hk
      refine ⟨?_, ?_⟩
      · intro h
        apply hab
        have h1 : (p ^ (k + 1)) b = a := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        exact (sameCycle_of_nat_pow h1).symm
      · intro h
        have h1 : (p ^ (k + 1)) b = b := by rw [pow_succ', Perm.mul_apply, h, perm_apply_inv p]
        have hlt : n - (k + 1) < n := by omega
        have h2 : (p ^ (n - (k + 1))) b = y := by
          have h3 : (p ^ (n - (k + 1))) ((p ^ (k + 1)) b) = (p ^ n) b := by
            rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [h1, hn] at h3
          exact h3
        exact Nat.find_min hex hlt h2
    exact sameCycle_of_nat_pow (by rw [hstep b n hr, hn])
  have hclosed : ∀ u, (p.SameCycle a u ∨ p.SameCycle b u) →
      (p.SameCycle a (q u) ∨ p.SameCycle b (q u)) := by
    intro u hu
    change p.SameCycle a (swap a b (p u)) ∨ p.SameCycle b (swap a b (p u))
    by_cases h1 : p u = a
    · rw [h1, swap_apply_left]; exact Or.inr (SameCycle.refl p b)
    · by_cases h2 : p u = b
      · rw [h2, swap_apply_right]; exact Or.inl (SameCycle.refl p a)
      · rw [swap_apply_of_ne_of_ne h1 h2]
        rcases hu with ha | hb
        · exact Or.inl (sameCycle_apply_right.mpr ha)
        · exact Or.inr (sameCycle_apply_right.mpr hb)
  have hpow : ∀ n : ℕ, p.SameCycle a ((q ^ n) a) ∨ p.SameCycle b ((q ^ n) a) := by
    intro n
    induction n with
    | zero => exact Or.inl (SameCycle.refl p a)
    | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hclosed _ ih
  intro x
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := hx.exists_nat_pow_eq
    rw [← hn]
    exact hpow n
  · intro hx
    rcases hx with ha | hb
    · exact hqa x ha
    · exact hqab.trans (hqb x hb)

private lemma sameCycle_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (swap a b * p).SameCycle x y ↔ p.SameCycle x y := by
  have hfix : ∀ z, p.SameCycle x z → (swap a b * p) z = p z := by
    intro z hz
    change swap a b (p z) = p z
    apply swap_apply_of_ne_of_ne
    · intro h; exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
    · intro h; exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
  have hpow : ∀ k : ℕ, ((swap a b * p) ^ k) x = (p ^ k) x := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
      exact hfix _ (sameCycle_of_nat_pow rfl)
  constructor
  · intro hq
    obtain ⟨n, hn⟩ := hq.exists_nat_pow_eq
    rw [hpow n] at hn
    exact sameCycle_of_nat_pow hn
  · intro hp
    obtain ⟨n, hn⟩ := hp.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [hpow n, hn])

private lemma sameCycle_mul_swap {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    ∀ x : α, (p * swap a b).SameCycle a x ↔ p.SameCycle a x ∨ p.SameCycle b x := by
  intro x
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle a x ↔
      (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ a)) = x
      rw [hk, perm_apply_inv p]
  rw [h1]
  have hpa : (swap a b * p).SameCycle a (p⁻¹ a) :=
    (sameCycle_swap_mul p hab (p⁻¹ a)).mpr (Or.inl ⟨-1, by simp⟩)
  have h2 : (swap a b * p).SameCycle (p⁻¹ a) (p⁻¹ x) ↔ (swap a b * p).SameCycle a (p⁻¹ x) :=
    ⟨fun h => hpa.trans h, fun h => hpa.symm.trans h⟩
  rw [h2, sameCycle_swap_mul p hab (p⁻¹ x)]
  simp [sameCycle_symm_apply_right]

private lemma sameCycle_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x y : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    (p * swap a b).SameCycle x y ↔ p.SameCycle x y := by
  have hconj : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [hconj]
  have h1 : (p * (swap a b * p) * p⁻¹).SameCycle x y ↔
      (swap a b * p).SameCycle (p⁻¹ x) (p⁻¹ y) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg (fun z => p⁻¹ z) hk
      rw [conj_zpow] at this
      simpa using this
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [conj_zpow]
      change p (((swap a b * p) ^ k) (p⁻¹ x)) = y
      rw [hk, perm_apply_inv p]
  rw [h1]
  have ha' : ¬ p.SameCycle a (p⁻¹ x) := fun h => ha (sameCycle_symm_apply_right.mp h)
  have hb' : ¬ p.SameCycle b (p⁻¹ x) := fun h => hb (sameCycle_symm_apply_right.mp h)
  rw [sameCycle_swap_mul_other p ha' hb']
  exact ⟨fun h => by
      have := sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
      simpa using this,
    fun h => sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩

private lemma oL_swap_mul_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (swap a b * p) a = oL p a + oL p b := by
  have horb : orbSet (swap a b * p) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_mul_swap_left {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b : α} (hab : ¬ p.SameCycle a b) :
    oL (p * swap a b) a = oL p a + oL p b := by
  have horb : orbSet (p * swap a b) a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_mul_swap p hab x
  simp only [oL, horb, Finset.card_union_of_disjoint (orbSet_disjoint hab)]

private lemma oL_swap_mul_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (swap a b * p) x = oL p x := by
  have horb : orbSet (swap a b * p) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_swap_mul_other p ha hb
  simp [oL, horb]

private lemma oL_mul_swap_other {α : Type*} [Fintype α] [DecidableEq α]
    (p : Perm α) {a b x : α} (ha : ¬ p.SameCycle a x) (hb : ¬ p.SameCycle b x) :
    oL (p * swap a b) x = oL p x := by
  have horb : orbSet (p * swap a b) x = orbSet p x := by
    ext y
    simp only [mem_orbSet]
    exact sameCycle_mul_swap_other p ha hb
  simp [oL, horb]

private def ext0 {m : ℕ} (p : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun i => (p i).succ)
  invFun := Fin.cases 0 (fun i => (p⁻¹ i).succ)
  left_inv := Fin.cases rfl (fun i => by simp)
  right_inv := Fin.cases rfl (fun i => by simp)

private lemma ext0_zero {m : ℕ} (p : Perm (Fin m)) : ext0 p 0 = 0 := rfl

private lemma ext0_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ext0 p i.succ = (p i).succ := rfl

private lemma ext0_one {m : ℕ} : ext0 (1 : Perm (Fin m)) = 1 := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_mul {m : ℕ} (p q : Perm (Fin m)) : ext0 (p * q) = ext0 p * ext0 q := by
  ext x; exact Fin.cases rfl (fun _ => rfl) x

private lemma ext0_pow {m : ℕ} (p : Perm (Fin m)) (k : ℕ) :
    ext0 (p ^ k) = (ext0 p) ^ k := by
  induction k with
  | zero => exact ext0_one
  | succ k ih => rw [pow_succ, pow_succ, ext0_mul, ih]

private lemma ext0_sameCycle_succ {m : ℕ} (p : Perm (Fin m)) (i j : Fin m) :
    (ext0 p).SameCycle i.succ j.succ ↔ p.SameCycle i j := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    rw [← ext0_pow, ext0_succ] at hk
    exact sameCycle_of_nat_pow (Fin.succ_injective _ hk)
  · intro h
    obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
    exact sameCycle_of_nat_pow (by rw [← ext0_pow, ext0_succ, hk])

private lemma ext0_not_sameCycle_zero {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    ¬ (ext0 p).SameCycle i.succ 0 := by
  intro h
  have := h.symm.eq_of_left (ext0_zero p)
  exact Fin.succ_ne_zero i this.symm

private lemma ext0_sameCycle_iff {m : ℕ} (p : Perm (Fin m)) (a b : Fin m) :
    (ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv : (ext0 p)⁻¹ = ext0 p⁻¹ := by
    apply Equiv.ext; intro v
    refine Fin.cases ?_ (fun i => ?_) v
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_zero]
    · rw [Perm.inv_eq_iff_eq]; simp [ext0_succ]
  have hpow : ∀ n : ℤ, (ext0 p ^ n) a.succ = ((p ^ n) a).succ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        ext0_succ, zpow_add, zpow_one, Perm.mul_apply]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        hinv, ext0_succ, zpow_add, zpow_neg_one, Perm.mul_apply]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow] at hk; exact Fin.succ_injective _ hk
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩; rw [hpow, hk]

private lemma ext0_oL_zero {m : ℕ} (p : Perm (Fin m)) : oL (ext0 p) 0 = 1 :=
  (oL_eq_one_iff (ext0 p) 0).mpr (ext0_zero p)

private lemma ext0_oL_succ {m : ℕ} (p : Perm (Fin m)) (i : Fin m) :
    oL (ext0 p) i.succ = oL p i := by
  have hbij : orbSet (ext0 p) i.succ = (orbSet p i).image Fin.succ := by
    ext x
    refine Fin.cases ?_ (fun j => ?_) x
    · simp [mem_orbSet, ext0_not_sameCycle_zero]
    · simp only [mem_orbSet, Finset.mem_image, ext0_sameCycle_succ, Fin.succ_inj]
      exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨k, hk, hkj⟩ => hkj ▸ hk⟩
  simp only [oL, hbij, Finset.card_image_of_injective _ (Fin.succ_injective m)]

private lemma ext0_cycleType {m : ℕ} (p : Perm (Fin m)) :
    (ext0 p).cycleType = p.cycleType := by
  let f : Fin m ≃ {x : Fin (m + 1) // x ≠ 0} :=
    { toFun := fun i => ⟨i.succ, Fin.succ_ne_zero i⟩
      invFun := fun x => x.1.pred x.2
      left_inv := fun i => Fin.pred_succ i
      right_inv := fun x => Subtype.ext (Fin.succ_pred x.1 x.2) }
  have h : ext0 p = p.extendDomain f := by
    apply Equiv.ext
    intro x
    refine Fin.cases ?_ (fun i => ?_) x
    · rw [ext0_zero]
      symm
      exact Equiv.Perm.extendDomain_apply_not_subtype p f (b := (0 : Fin (m + 1))) (by simp)
    · rw [ext0_succ]
      symm
      exact Equiv.Perm.extendDomain_apply_image p f i
  rw [h, Equiv.Perm.cycleType_extendDomain f]

private lemma sameCycle_mul_swap_zero_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (ext0 p * swap u.succ (0 : Fin (m + 1))).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  let t : Perm (Fin (m + 1)) := swap u.succ 0
  let q : Perm (Fin (m + 1)) := ext0 p * t
  have hq0 : q 0 = (p u).succ := by simp [q, t, ext0_succ]
  have hqu : q u.succ = 0 := by simp [q, t, ext0_zero]
  have hqne : ∀ i : Fin m, i ≠ u → q i.succ = (p i).succ := by
    intro i hi
    have hne : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
    simp [q, t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero i), ext0_succ]
  have hstep : ∀ i : Fin m, q.SameCycle i.succ (p i).succ := by
    intro i
    by_cases hi : i = u
    · rw [hi]
      refine ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Perm.mul_apply, hqu, hq0]
    · exact ⟨1, by simp [hqne i hi]⟩
  constructor
  · intro h
    by_contra hne
    have hinv : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q v = j.succ → p.SameCycle a j) := by
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        have hau : p.SameCycle a u := h0 rfl
        rw [hq0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact hau.trans ⟨1, rfl⟩⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = u
        · rw [hi, hqu]
          exact ⟨fun _ => hi ▸ hai, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · rw [hqne i hi]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨1, rfl⟩⟩
    have hinv_back : ∀ v : Fin (m + 1),
        (v = 0 → p.SameCycle a u) →
        (∀ i : Fin m, v = i.succ → p.SameCycle a i) →
        (q⁻¹ v = 0 → p.SameCycle a u) ∧ (∀ j : Fin m, q⁻¹ v = j.succ → p.SameCycle a j) := by
      have hqinv0 : q⁻¹ 0 = u.succ := by rw [Perm.inv_eq_iff_eq]; exact hqu.symm
      have hqinvpu : q⁻¹ (p u).succ = 0 := by rw [Perm.inv_eq_iff_eq]; exact hq0.symm
      intro v
      refine Fin.cases ?_ (fun i => ?_) v
      · intro h0 _
        rw [hqinv0]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [← Fin.succ_injective _ hj]; exact h0 rfl⟩
      · intro _ hs
        have hai : p.SameCycle a i := hs i rfl
        by_cases hi : i = p u
        · subst hi; rw [hqinvpu]
          exact ⟨fun _ => hai.trans ⟨-1, by simp⟩, fun j hj => absurd hj.symm (Fin.succ_ne_zero j)⟩
        · have hne' : p⁻¹ i ≠ u := fun heq => hi (by rw [← heq]; simp)
          have hqinv : q⁻¹ i.succ = (p⁻¹ i).succ := by
            rw [Perm.inv_eq_iff_eq]; rw [hqne (p⁻¹ i) hne']; simp
          rw [hqinv]
          exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
            fun j hj => by rw [← Fin.succ_injective _ hj]; exact hai.trans ⟨-1, rfl⟩⟩
    rcases h with ⟨k, hk⟩
    have hpred : ∀ n : ℤ,
        ((q ^ n) a.succ = 0 → p.SameCycle a u) ∧
        (∀ j : Fin m, (q ^ n) a.succ = j.succ → p.SameCycle a j) := by
      intro n
      induction n using Int.induction_on with
      | zero =>
        simp only [zpow_zero, Perm.coe_one, id_eq]
        exact ⟨fun h0' => absurd h0' (Fin.succ_ne_zero _),
          fun j hj => by rw [Fin.succ_injective _ hj]⟩
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact hinv _ ih.1 ih.2
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        exact hinv_back _ ih.1 ih.2
    exact hne ((hpred k).2 b hk)
  · rintro ⟨k, hk⟩
    have hpow : ∀ n : ℤ, q.SameCycle a.succ ((p ^ n) a).succ := by
      intro n
      induction n using Int.induction_on with
      | zero => simpa using SameCycle.refl q a.succ
      | succ n ih =>
        rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply]
        exact ih.trans (hstep ((p ^ (n : ℤ)) a))
      | pred n ih =>
        rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply]
        have hs := hstep (p⁻¹ ((p ^ (-(n : ℤ))) a))
        rw [perm_apply_inv] at hs
        exact ih.trans hs.symm
    have := hpow k
    rwa [hk] at this

private lemma sameCycle_swap_zero_mul_iff {m : ℕ} (p : Perm (Fin m)) (u a b : Fin m) :
    (swap u.succ (0 : Fin (m + 1)) * ext0 p).SameCycle a.succ b.succ ↔ p.SameCycle a b := by
  have hinv_eq : (swap u.succ (0 : Fin (m + 1)) * ext0 p)⁻¹ = ext0 p⁻¹ * swap u.succ 0 := by
    rw [mul_inv_rev, swap_inv]
    congr 1
  rw [← sameCycle_inv_iff, hinv_eq, sameCycle_mul_swap_zero_iff, sameCycle_inv_iff]

private lemma fullCycleType_conj {d : ℕ} (p q : Perm (Fin d)) :
    fullCycleType (q * p * q⁻¹) = fullCycleType p := by
  simp [fullCycleType]

private lemma fullCycleType_inv {d : ℕ} (p : Perm (Fin d)) :
    fullCycleType p⁻¹ = fullCycleType p := by
  simp [fullCycleType]

private lemma realizable_cast {d d' : ℕ} (h : d = d') {a b c : Multiset ℕ}
    (hr : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d'),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  subst h
  exact hr

private lemma transitive_iff_yz {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔ ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({y, z} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · have hx : u = (y * z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using hxyz)
        rw [hx]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
      · exact Subgroup.subset_closure (by simp)
      · exact Subgroup.subset_closure (by simp)
    · exact Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
  change (∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin d))), g i = j) ↔ _
  rw [heq]

private lemma transitive_iff_xy {d : ℕ} {x y z : Perm (Fin d)} (hxyz : x * y * z = 1) :
    Transitive x y z ↔
      ∀ i j : Fin d, ∃ g ∈ Subgroup.closure ({x, y} : Set (Perm (Fin d))), g i = j := by
  have heq : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) =
      Subgroup.closure ({x, y} : Set (Perm (Fin d))) := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]; exact Subgroup.subset_closure (by simp)
      · rw [hg]
        have hz : z = (x * y)⁻¹ := eq_inv_of_mul_eq_one_right hxyz
        rw [hz]
        exact Subgroup.inv_mem _ (Subgroup.mul_mem _
          (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp)))
    · exact Subgroup.closure_mono (by
        intro g hg; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢; tauto)
  simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive, heq]

private lemma realizable_swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [fullCycleType_inv, hx], by rw [fullCycleType_inv, hz],
    by rw [fullCycleType_inv, hy], ?_, ?_⟩
  · have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    have h2 : z⁻¹ * y⁻¹ = x := by
      have := congrArg Inv.inv h1
      simpa [mul_inv_rev] using this
    rw [mul_assoc, h2, inv_mul_cancel]
  · intro i j
    rcases htr i j with ⟨g, hg, hgj⟩
    refine ⟨g, ?_, hgj⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact hsub hg

private lemma fullCycleType_swap_mul {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (swap a b * p) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  classical
  let q := swap a b * p
  have hne : a ≠ b := fun h => hab (h ▸ SameCycle.refl p a)
  let ca := p.cycleOf a
  let cb := p.cycleOf b
  let qa := q.cycleOf a
  let r := p * ca⁻¹ * cb⁻¹
  have hca_inv : ∀ x, p.SameCycle a x → ca⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle a (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hca_inv_not : ∀ x, ¬ p.SameCycle a x → ca⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hcb_inv : ∀ x, p.SameCycle b x → cb⁻¹ x = p⁻¹ x := by
    intro x hx
    rw [inv_eq_iff_eq]
    have h1 : p.SameCycle b (p⁻¹ x) := sameCycle_symm_apply_right.mpr hx
    rw [h1.cycleOf_apply, perm_apply_inv p]
  have hcb_inv_not : ∀ x, ¬ p.SameCycle b x → cb⁻¹ x = x := by
    intro x hx
    rw [inv_eq_iff_eq]
    exact (cycleOf_apply_of_not_sameCycle hx).symm
  have hdisj_ab : ca.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle a x
    · right; exact cycleOf_apply_of_not_sameCycle (fun h => hab (hx.trans h.symm))
    · left; exact cycleOf_apply_of_not_sameCycle hx
  have hr_a : ∀ x, p.SameCycle a x → r x = x := by
    intro x hx
    have hnb : ¬ p.SameCycle b x := fun h => hab (hx.trans h.symm)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv_not x hnb, hca_inv x hx, perm_apply_inv p]
  have hr_b : ∀ x, p.SameCycle b x → r x = x := by
    intro x hx
    have hna : ¬ p.SameCycle a x := fun h => hab (h.trans hx.symm)
    have hna' : ¬ p.SameCycle a (p⁻¹ x) := fun h => hna (sameCycle_symm_apply_right.mp h)
    change p (ca⁻¹ (cb⁻¹ x)) = x
    rw [hcb_inv x hx, hca_inv_not (p⁻¹ x) hna', perm_apply_inv p]
  have hdisj_ra : r.Disjoint ca := by
    intro x
    by_cases hx : p.SameCycle a x
    · exact Or.inl (hr_a x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hdisj_rb : r.Disjoint cb := by
    intro x
    by_cases hx : p.SameCycle b x
    · exact Or.inl (hr_b x hx)
    · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
  have hp_eq : p = ca * cb * r := by
    have h1 : ca * cb = cb * ca := hdisj_ab.commute
    have h2 : r * ca = ca * r := hdisj_ra.commute
    have h3 : r * cb = cb * r := hdisj_rb.commute
    have h4 : ca * cb⁻¹ = cb⁻¹ * ca := hdisj_ab.inv_right.commute
    calc p = p * (ca⁻¹ * ca) * (cb⁻¹ * cb) := by simp
      _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by
        calc p * (ca⁻¹ * ca) * (cb⁻¹ * cb)
          = p * ca⁻¹ * (ca * cb⁻¹) * cb := by simp [mul_assoc]
          _ = p * ca⁻¹ * (cb⁻¹ * ca) * cb := by rw [h4]
          _ = (p * ca⁻¹ * cb⁻¹) * (ca * cb) := by simp [mul_assoc]
          _ = (p * ca⁻¹ * cb⁻¹) * (cb * ca) := by rw [h1]
          _ = (p * ca⁻¹ * cb⁻¹) * cb * ca := by simp [mul_assoc]
      _ = r * cb * ca := rfl
      _ = cb * r * ca := by rw [h3]
      _ = cb * (r * ca) := by rw [mul_assoc]
      _ = cb * (ca * r) := by rw [h2]
      _ = (cb * ca) * r := by rw [← mul_assoc]
      _ = (ca * cb) * r := by rw [h1]
  have horb_q : orbSet q a = orbSet p a ∪ orbSet p b := by
    ext x
    simp only [mem_orbSet, Finset.mem_union]
    exact sameCycle_swap_mul p hab x
  have hqa_ne : q a ≠ a := by
    intro h
    have hqab : q.SameCycle a b := (sameCycle_swap_mul p hab b).mpr (Or.inr (SameCycle.refl p b))
    exact hne (hqab.eq_of_left h)
  have hqa_cyc : qa.IsCycle := isCycle_cycleOf q hqa_ne
  have hqa_card : qa.support.card = oL p a + oL p b := by
    rw [← orbSet_eq_support_cycleOf hqa_ne, horb_q,
      Finset.card_union_of_disjoint (orbSet_disjoint hab)]
    rfl
  have hdisj_qar : qa.Disjoint r := by
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · rcases hx with ha | hb
      · exact Or.inr (hr_a x ha)
      · exact Or.inr (hr_b x hb)
    · left
      exact cycleOf_apply_of_not_sameCycle (fun h => hx ((sameCycle_swap_mul p hab x).mp h))
  have hq_eq : q = qa * r := by
    apply Equiv.ext
    intro x
    by_cases hx : p.SameCycle a x ∨ p.SameCycle b x
    · have hrx : r x = x := by rcases hx with ha | hb; exact hr_a x ha; exact hr_b x hb
      have hqx : q.SameCycle a x := (sameCycle_swap_mul p hab x).mpr hx
      change q x = qa (r x)
      rw [hrx, hqx.cycleOf_apply]
    · push Not at hx
      have hrx : r x = p x := by
        change p (ca⁻¹ (cb⁻¹ x)) = p x
        rw [hcb_inv_not x hx.2, hca_inv_not x hx.1]
      have hnq : ¬ q.SameCycle a (p x) := fun h => by
        rcases (sameCycle_swap_mul p hab (p x)).mp h with h1 | h2
        · exact hx.1 (sameCycle_apply_right.mp h1)
        · exact hx.2 (sameCycle_apply_right.mp h2)
      have hqapx : qa (p x) = p x := cycleOf_apply_of_not_sameCycle hnq
      have hqx : q x = p x := by
        change swap a b (p x) = p x
        apply swap_apply_of_ne_of_ne
        · intro h; exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
        · intro h; exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
      change q x = qa (r x)
      rw [hrx, hqapx, hqx]
  have hq_ct : q.cycleType = {oL p a + oL p b} + r.cycleType := by
    rw [hq_eq, hdisj_qar.cycleType_mul, hqa_cyc.cycleType, hqa_card]
  have hp_ct : p.cycleType = ca.cycleType + cb.cycleType + r.cycleType := by
    have hdisj_abr : (ca * cb).Disjoint r := hdisj_ra.symm.mul_left hdisj_rb.symm
    rw [hp_eq, hdisj_abr.cycleType_mul, hdisj_ab.cycleType_mul]
  have hunit : ∀ u : Fin d,
      (p.cycleOf u).cycleType + (if p u = u then {1} else 0) = {oL p u} ∧
      (p.cycleOf u).cycleType.sum + (if p u = u then 1 else 0) = oL p u := by
    intro u
    by_cases hu : p u = u
    · have h1 : p.cycleOf u = 1 := (cycleOf_eq_one_iff p).mpr hu
      have h2 : oL p u = 1 := (oL_eq_one_iff p u).mpr hu
      simp [hu, h1, h2]
    · have h1 : (p.cycleOf u).IsCycle := isCycle_cycleOf p hu
      have h2 : oL p u = (p.cycleOf u).support.card := oL_eq_card_cycleOf hu
      simp [hu, h1.cycleType, h2]
  have hua := hunit a
  have hub := hunit b
  have hqle := cycleType_sum_le q
  have hple := cycleType_sum_le p
  have hfix_cnt : (if p a = a then 1 else 0) + (if p b = b then 1 else 0) +
      (d - q.cycleType.sum) = d - p.cycleType.sum := by
    have h1 : q.cycleType.sum = oL p a + oL p b + r.cycleType.sum := by rw [hq_ct]; simp
    have h2 : p.cycleType.sum = ca.cycleType.sum + cb.cycleType.sum + r.cycleType.sum := by
      rw [hp_ct]; simp [add_assoc]
    have h3 : ca.cycleType.sum + (if p a = a then 1 else 0) = oL p a := hua.2
    have h4 : cb.cycleType.sum + (if p b = b then 1 else 0) = oL p b := hub.2
    omega
  have hrep : Multiset.replicate (d - p.cycleType.sum) 1 =
      (if p a = a then {1} else 0) + (if p b = b then {1} else 0) +
      Multiset.replicate (d - q.cycleType.sum) 1 := by
    rw [← hfix_cnt, Multiset.replicate_add, Multiset.replicate_add]
    congr 1; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  change q.cycleType + Multiset.replicate (d - q.cycleType.sum) 1 + {oL p a, oL p b} =
    p.cycleType + Multiset.replicate (d - p.cycleType.sum) 1 + {oL p a + oL p b}
  rw [hrep, hq_ct, hp_ct]
  have hpair : ({oL p a, oL p b} : Multiset ℕ) = {oL p a} + {oL p b} := rfl
  rw [hpair, ← hua.1, ← hub.1]
  simp only [ca, cb]
  abel

private lemma fullCycleType_mul_swap {d : ℕ} (p : Perm (Fin d)) {a b : Fin d}
    (hab : ¬ p.SameCycle a b) :
    fullCycleType (p * swap a b) + {oL p a, oL p b} = fullCycleType p + {oL p a + oL p b} := by
  have h : p * swap a b = p * (swap a b * p) * p⁻¹ := by group
  rw [h, fullCycleType_conj]
  exact fullCycleType_swap_mul p hab

private lemma oL_eq_of_fullCycleType_singleton {m : ℕ} {p : Perm (Fin m)}
    (hp : fullCycleType p = {m}) (u : Fin m) : oL p u = m := by
  have hpos : 0 < m := Fin.pos u
  by_cases hm1 : m = 1
  · subst hm1
    have hpu : p u = u := Subsingleton.elim _ _
    exact (oL_eq_one_iff p u).mpr hpu
  · have h2 : 2 ≤ m := by omega
    have hct : p.cycleType = {m} := by
      have h1 : ∀ k ∈ p.cycleType, 2 ≤ k := fun k hk => two_le_of_mem_cycleType hk
      have hsub : p.cycleType ≤ fullCycleType p := by simp [fullCycleType]
      rw [hp] at hsub
      rcases Multiset.le_singleton.mp hsub with h0 | hfull
      · exfalso
        have hsum : (fullCycleType p).sum = m := by rw [hp]; simp
        have hcard : (fullCycleType p).card = 1 := by rw [hp]; simp
        simp only [fullCycleType, h0, zero_add, Multiset.sum_zero, Nat.sub_zero,
          Multiset.card_replicate] at hcard
        omega
      · exact hfull
    have hsupp : p.support.card = m := by
      rw [← sum_cycleType, hct]; simp
    have hsu : p.support = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hsupp)
    have hne : p u ≠ u := mem_support.mp (hsu ▸ Finset.mem_univ u)
    have hcyc : p.IsCycle := by
      rw [← Equiv.Perm.card_cycleType_eq_one, hct]; simp
    have horb : orbSet p u = Finset.univ := by
      ext x
      simp only [mem_orbSet, Finset.mem_univ, iff_true]
      exact hcyc.sameCycle hne (mem_support.mp (hsu ▸ Finset.mem_univ x))
    simp [oL, horb]

private lemma exists_other_elem_of_fullCycleType {m : ℕ} (p : Perm (Fin m)) (u : Fin m)
    {k : ℕ} {rest : Multiset ℕ} (h : fullCycleType p = oL p u ::ₘ k ::ₘ rest) :
    ∃ v : Fin m, ¬ p.SameCycle u v ∧ oL p v = k := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hcnt : (fullCycleType p).count 1 = (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
      have hno1 : p.cycleType.count 1 = 0 :=
        Multiset.count_eq_zero.mpr (fun h1 => by have := two_le_of_mem_cycleType h1; omega)
      have hfix_card : (Finset.univ.filter (fun x : Fin m => p x = x)).card = m - p.cycleType.sum := by
        rw [sum_cycleType]
        have hcompl : (Finset.univ.filter (fun x : Fin m => p x = x)) = p.supportᶜ := by
          ext x; simp [mem_support]
        rw [hcompl, Finset.card_compl, Fintype.card_fin]
      simp [fullCycleType, Multiset.count_add, hno1, hfix_card]
    by_cases hpu : p u = u
    · have hou : oL p u = 1 := (oL_eq_one_iff p u).mpr hpu
      have hge2 : 1 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h, hou]
        simp
      obtain ⟨v, hv_mem, hvu⟩ := Finset.exists_mem_ne hge2 u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hvu (hsc.eq_of_left hpu).symm, (oL_eq_one_iff p v).mpr hv_mem⟩
    · have hge1 : 0 < (Finset.univ.filter (fun x : Fin m => p x = x)).card := by
        rw [← hcnt, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      obtain ⟨v, hv_mem⟩ := Finset.card_pos.mp hge1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      refine ⟨v, fun hsc => hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem), (oL_eq_one_iff p v).mpr hv_mem⟩
  · have hk_pos : 0 < k := by
      have hmem : k ∈ fullCycleType p := by rw [h]; simp
      simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
      rcases hmem with hct | ⟨_, rfl⟩
      · have := two_le_of_mem_cycleType hct; omega
      · omega
    have hk2 : 2 ≤ k := by omega
    have hct_count : ∀ x, 2 ≤ x → (fullCycleType p).count x = p.cycleType.count x := by
      intro x hx
      have hrep : (Multiset.replicate (m - p.cycleType.sum) 1).count x = 0 :=
        Multiset.count_eq_zero.mpr (fun hm => by
          have := (Multiset.mem_replicate.mp hm).2; omega)
      simp [fullCycleType, Multiset.count_add, hrep]
    have hct_def : p.cycleType = p.cycleFactorsFinset.val.map (fun c => c.support.card) :=
      Equiv.Perm.cycleType_def p
    by_cases hkeq : oL p u = k
    · have hpu : p u ≠ u := fun h1 => by have := (oL_eq_one_iff p u).mpr h1; omega
      have hge2 : 2 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h, hkeq]; simp
      rw [hct_def, Multiset.count_map] at hge2
      have hcard_f : 1 < (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
        have hfeq : (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card =
            (Multiset.filter (fun a : Perm (Fin m) => k = a.support.card) p.cycleFactorsFinset.val).card := by
          change (Multiset.filter (fun c : Perm (Fin m) => c.support.card = k) p.cycleFactorsFinset.val).card = _
          congr 1; apply Multiset.filter_congr; intro c _; exact eq_comm
        omega
      obtain ⟨c, hc_mem, hne_c⟩ := Finset.exists_mem_ne hcard_f (p.cycleOf u)
      simp only [Finset.mem_filter] at hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
      refine ⟨v, ?_, ?_⟩
      · intro hsc
        exact hne_c (by rw [← hcv, hsc.cycleOf_eq])
      · rw [oL_eq_card_cycleOf hpv, hcv, hc_mem.2]
    · have hge1 : 1 ≤ p.cycleType.count k := by
        rw [← hct_count k hk2, h]
        simp only [Multiset.count_cons]
        split_ifs <;> omega
      have hk_mem : k ∈ p.cycleType := Multiset.count_pos.mp (by omega)
      rw [hct_def, Multiset.mem_map] at hk_mem
      rcases hk_mem with ⟨c, hc_mem, hc_card⟩
      have hc_cf : c ∈ p.cycleFactorsFinset := hc_mem
      obtain ⟨v, hv_supp⟩ := Finset.card_pos.mp (by omega : 0 < c.support.card)
      have hcv : p.cycleOf v = c :=
        ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_cf v).mpr hv_supp).symm
      have hpv : p v ≠ v := by
        have h1 : c v ≠ v := mem_support.mp hv_supp
        rwa [(mem_cycleFactorsFinset_iff.mp hc_cf).2 v hv_supp] at h1
      have hov : oL p v = k := by rw [oL_eq_card_cycleOf hpv, hcv, hc_card]
      exact ⟨v, fun hsc => hkeq (by rw [oL_of_sameCycle hsc, hov]), hov⟩

private lemma ext0_fullCycleType {m : ℕ} (p : Perm (Fin m)) :
    fullCycleType (ext0 p) = fullCycleType p + {1} := by
  have hle := cycleType_sum_le p
  simp only [fullCycleType, ext0_cycleType]
  have hsub : m + 1 - p.cycleType.sum = (m - p.cycleType.sum) + 1 := by omega
  rw [hsub, Multiset.replicate_add, Multiset.replicate_one, add_assoc]

private lemma mul_count_fullCycleType {d : ℕ} (p : Perm (Fin d)) (m : ℕ) :
    m * (fullCycleType p).count m = (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
  classical
  rcases m with _ | _ | m'
  · rw [zero_mul, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _; exact (oL_pos p u).ne'
  · change 1 * (fullCycleType p).count 1 = (Finset.univ.filter (fun u : Fin d => oL p u = 1)).card
    have hct : (fullCycleType p).count 1 = d - p.cycleType.sum := by
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate_self]
      have h0 : p.cycleType.count 1 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        have := p.two_le_of_mem_cycleType h; omega)
      omega
    rw [one_mul, hct, Perm.sum_cycleType]
    have hfilt : Finset.univ.filter (fun u : Fin d => oL p u = 1) = Finset.univ \ p.support := by
      ext u; simp [oL_eq_one_iff, Perm.mem_support]
    rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  · set k := m' + 2
    have hct : (fullCycleType p).count k = (p.cycleFactorsFinset.filter (fun c => c.support.card = k)).card := by
      have hne1 : 1 ≠ k := by omega
      simp only [fullCycleType, Multiset.count_add, Multiset.count_replicate, hne1, ↓reduceIte, add_zero]
      rw [Perm.cycleType_def, multiset_count_map_eq_card_filter]
      rfl
    rw [hct]
    let S := p.cycleFactorsFinset.filter (fun c => c.support.card = k)
    have hbi : Finset.univ.filter (fun u : Fin d => oL p u = k) = S.biUnion (fun c => c.support) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
      constructor
      · intro ho
        have hu_ne : p u ≠ u := fun hfix => by rw [(oL_eq_one_iff p u).mpr hfix] at ho; omega
        have hcy : p.cycleOf u ∈ p.cycleFactorsFinset :=
          p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
        refine ⟨p.cycleOf u, ⟨hcy, ?_⟩, ?_⟩
        · rw [← oL_eq_card_cycleOf hu_ne]; exact ho
        · rw [Perm.mem_support, Perm.cycleOf_apply_self]; exact hu_ne
      · rintro ⟨c, ⟨hc_mem, hc_card⟩, hu_in⟩
        have hcu : c u = p u := (p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
        have hu_ne : p u ≠ u := by rw [← hcu]; exact Perm.mem_support.mp hu_in
        have hc_eq : p.cycleOf u = c := by
          have h1 : p.cycleOf u ∈ p.cycleFactorsFinset :=
            p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hu_ne)
          by_contra hne
          have hd := p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u
          rcases hd with h0 | h0
          · rw [Perm.cycleOf_apply_self] at h0; exact hu_ne h0
          · exact Perm.mem_support.mp hu_in h0
        rw [oL_eq_card_cycleOf hu_ne, hc_eq, hc_card]
    rw [hbi, Finset.card_biUnion]
    · calc k * S.card = ∑ _c ∈ S, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = ∑ c ∈ S, c.support.card := Finset.sum_congr rfl (fun c hc => (Finset.mem_filter.mp hc).2.symm)
    · intro c1 hc1 c2 hc2 hne
      have hd := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc1).1 (Finset.mem_filter.mp hc2).1 hne
      exact hd.disjoint_support

private lemma exists_mem_oL_of_mem_fullCycleType {d m : ℕ} {p : Perm (Fin d)}
    (hm : m ∈ fullCycleType p) : ∃ u : Fin d, oL p u = m := by
  classical
  have hpos : 0 < (fullCycleType p).count m := Multiset.count_pos.mpr hm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hm
    rcases hm with h | ⟨_, h⟩
    · have := p.two_le_of_mem_cycleType h; omega
    · omega
  have hcard : 0 < (Finset.univ.filter (fun u : Fin d => oL p u = m)).card := by
    rw [← mul_count_fullCycleType]; exact Nat.mul_pos hm_pos hpos
  rcases Finset.card_pos.mp hcard with ⟨u, hu⟩
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

private lemma oL_mem_fullCycleType {d : ℕ} (p : Perm (Fin d)) (u : Fin d) :
    oL p u ∈ fullCycleType p := by
  classical
  rw [← Multiset.count_pos]
  have h1 := mul_count_fullCycleType p (oL p u)
  have hmem : u ∈ Finset.univ.filter (fun v : Fin d => oL p v = oL p u) := by simp
  have hpos : 0 < (Finset.univ.filter (fun v : Fin d => oL p v = oL p u)).card :=
    Finset.card_pos.mpr ⟨u, hmem⟩
  rw [← h1] at hpos
  exact Nat.pos_of_mul_pos_left hpos

private lemma a_split_r2 {d : ℕ} {a : Multiset ℕ} (ha : Branch d a)
    (hr2 : (a.filter (2 ≤ ·)).card = 2) :
    ∃ p q : ℕ, 2 ≤ p ∧ p ≤ q ∧ a = p ::ₘ q ::ₘ Multiset.replicate (a.count 1) 1 := by
  have hne : a.filter (2 ≤ ·) ≠ 0 := Multiset.card_pos.mp (by omega)
  rcases multiset_min_exists hne with ⟨p, hp_f, hp_le⟩
  have her_card : ((a.filter (2 ≤ ·)).erase p).card = 1 := by
    rw [Multiset.card_erase_of_mem hp_f, hr2]; rfl
  rcases Multiset.card_eq_one.mp her_card with ⟨q, hq_er⟩
  have hfilt_eq : a.filter (2 ≤ ·) = p ::ₘ {q} := by
    rw [← Multiset.cons_erase hp_f, hq_er]
  have hq_f : q ∈ a.filter (2 ≤ ·) := by rw [hfilt_eq]; simp
  have ha_lt2 : a.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (a.count 1) 1 := by
    ext x; rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases hx1 : x = 1
    · subst hx1; simp
    · simp only [if_neg (Ne.symm hx1)]
      split_ifs with h
      · rfl
      · exact Multiset.count_eq_zero.mpr (fun hm => by have := ha.1 x hm; omega)
  refine ⟨p, q, (Multiset.mem_filter.mp hp_f).2, hp_le q hq_f, ?_⟩
  have h1 := Multiset.filter_add_not (2 ≤ ·) a
  rw [hfilt_eq, ha_lt2] at h1
  conv_lhs => rw [← h1]
  simp only [← Multiset.singleton_add]; abel

/-- Cyclic rotation of realizability `(a, b, c) -> (b, c, a)`. -/
private lemma realizable_rot_abc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = b ∧ fullCycleType y = c ∧ fullCycleType z = a ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hxyz' : y * z * x = 1 := by
    calc y * z * x = x⁻¹ * (x * y * z) * x := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive y z x := by
    have hset : ({x, y, z} : Set (Perm (Fin d))) = {y, z, x} := by
      ext g; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hset ▸ hg, hgi⟩
  exact ⟨y, z, x, hfy, hfz, hfx, hxyz', htr'⟩

private lemma lift_opW {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y * t
    let z' := ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' = fullCycleType z + {1} ∧
    oL y' 0 = oL y u + 1 ∧ oL z' 0 = 1 ∧ y'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL z' e.succ = oL z e ∧ (∀ f : Fin m, z'.SameCycle e.succ f.succ ↔ z.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ext0 y * t = ty * ext0 y := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * ty * (ext0 y * t) * ext0 z := rfl
      _ = ext0 x * ty * (ty * ext0 y) * ext0 z := by rw [hty_conj]
      _ = ext0 x * (ty * ty) * ext0 y * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [ty]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0y : y' 0 = (y u).succ := by simp [y', t, ext0_succ]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ⟨z', hz', rfl⟩⟩
      by_cases hau : a = u
      · subst hau
        exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_zero, ext0_succ]⟩
      · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
        exact ⟨y', hy', by simp [y', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz (y u) i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 (y u) with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0y, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_mul_swap (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' = fullCycleType z + {1} := ext0_fullCycleType z
  have hy_sc0 : y'.SameCycle u.succ 0 :=
    (sameCycle_mul_swap (ext0 y) hny 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = oL y u + 1 := by
    rw [← oL_of_sameCycle hy_sc0, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero]
  have hoL_z0 : oL z' 0 = 1 := ext0_oL_zero z
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hy_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ z e, fun f => ext0_sameCycle_succ z e f⟩

private lemma lift_opB {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let ty := swap (y u).succ (0 : Fin (m + 1))
    let x' := ext0 x * ty
    let y' := ext0 y
    let z' := t * ext0 z
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    oL y' 0 = 1 ∧ oL z' 0 = oL z u + 1 ∧ z'.SameCycle u.succ 0 ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, oL y' e.succ = oL y e ∧ (∀ f : Fin m, y'.SameCycle e.succ f.succ ↔ y.SameCycle e f)) := by
  intro t ty x' y' z'
  have hty_conj : ty * ext0 y = ext0 y * t := by
    ext v
    refine Fin.cases ?_ (fun i => ?_) v
    · simp [t, ty, ext0_zero, ext0_succ]
    · by_cases hi : i = u
      · subst hi; simp [t, ty, ext0_zero, ext0_succ]
      · have hne1 : i.succ ≠ u.succ := fun h => hi (Fin.succ_injective _ h)
        have hne2 : (y i).succ ≠ (y u).succ := fun h => hi (y.injective (Fin.succ_injective _ h))
        simp [t, ty, ext0_succ, swap_apply_of_ne_of_ne hne1 (Fin.succ_ne_zero i),
          swap_apply_of_ne_of_ne hne2 (Fin.succ_ne_zero (y i))]
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = ext0 x * (ty * ext0 y) * (t * ext0 z) := by simp [x', y', z', mul_assoc]
      _ = ext0 x * (ext0 y * t) * (t * ext0 z) := by rw [hty_conj]
      _ = ext0 x * ext0 y * (t * t) * ext0 z := by group
      _ = ext0 x * ext0 y * ext0 z := by simp [t]
      _ = ext0 (x * y * z) := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : z' 0 = u.succ := by simp [z', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨⟨y', hy', rfl⟩, ?_⟩
      by_cases haz : z a = u
      · exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_succ, ext0_zero, haz]⟩
      · have hne : (z a).succ ≠ u.succ := fun h => haz (Fin.succ_injective _ h)
        exact ⟨z', hz', by simp [z', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (z a))]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * z', G.mul_mem hg hz', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' + {oL x (y u)} = fullCycleType x + {oL x (y u) + 1} := by
    have h := fullCycleType_mul_swap (ext0 x) hnx
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
    rw [hpair] at h
    simpa [x', ty, add_assoc, add_comm, add_left_comm] using h
  have hfy : fullCycleType y' = fullCycleType y + {1} := ext0_fullCycleType y
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_swap_mul (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  have hz_sc0 : z'.SameCycle u.succ 0 :=
    (sameCycle_swap_mul (ext0 z) hnz 0).mpr (Or.inr (SameCycle.refl _ 0))
  have hoL_y0 : oL y' 0 = 1 := ext0_oL_zero y
  have hoL_z0 : oL z' 0 = oL z u + 1 := by
    rw [← oL_of_sameCycle hz_sc0, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero]
  refine ⟨hmul, htr', hfx, hfy, hfz, hoL_y0, hoL_z0, hz_sc0, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e
    exact ⟨ext0_oL_succ y e, fun f => ext0_sameCycle_succ y e f⟩

private lemma lift_opA {m : ℕ} {x y z : Perm (Fin m)} (hxyz : x * y * z = 1)
    (htr : Transitive x y z) (u : Fin m) :
    let t := swap u.succ (0 : Fin (m + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' = fullCycleType x + {1} ∧
    fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} ∧
    fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} ∧
    (∀ e : Fin m, ¬ y.SameCycle u e → oL y' e.succ = oL y e ∧ ¬ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, y.SameCycle u e → oL y' e.succ = oL y e + 1 ∧ y'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, ¬ z.SameCycle u e → oL z' e.succ = oL z e ∧ ¬ z'.SameCycle u.succ e.succ) ∧
    (∀ e : Fin m, z.SameCycle u e → oL z' e.succ = oL z e + 1 ∧ z'.SameCycle u.succ e.succ) := by
  intro t x' y' z'
  have hmul : x' * y' * z' = 1 := by
    calc x' * y' * z' = t * ext0 x * (t * t) * ext0 y * ext0 z * t := by
          simp only [x', y', z', mul_assoc]
      _ = t * (ext0 x * ext0 y * ext0 z) * t := by simp [t, mul_assoc]
      _ = t * ext0 (x * y * z) * t := by rw [← ext0_mul, ← ext0_mul]
      _ = 1 := by rw [hxyz, ext0_one, mul_one]; simp [t]
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul]
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (m + 1))))
    have hy' : y' ∈ G := Subgroup.subset_closure (by simp)
    have hz' : z' ∈ G := Subgroup.subset_closure (by simp)
    have h0u : y' 0 = u.succ := by simp [y', t, ext0_zero]
    have hstep : ∀ a : Fin m,
        (∃ g ∈ G, g a.succ = (y a).succ) ∧ (∃ g ∈ G, g a.succ = (z a).succ) := by
      intro a
      refine ⟨?_, ?_⟩
      · by_cases hay : y a = u
        · exact ⟨y' * y', G.mul_mem hy' hy', by simp [y', t, ext0_succ, ext0_zero, hay]⟩
        · have hne : (y a).succ ≠ u.succ := fun h => hay (Fin.succ_injective _ h)
          exact ⟨y', hy', by simp [y', t, ext0_succ, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero (y a))]⟩
      · by_cases hau : a = u
        · subst hau
          exact ⟨z' * z', G.mul_mem hz' hz', by simp [z', t, ext0_zero, ext0_succ]⟩
        · have hne : a.succ ≠ u.succ := fun h => hau (Fin.succ_injective _ h)
          exact ⟨z', hz', by simp [z', t, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero a), ext0_succ]⟩
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin m))),
        ∀ a : Fin m, ∃ g ∈ G, g a.succ = (g0 a).succ := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro a; rcases hs with rfl | rfl
        · exact (hstep a).1
        · exact (hstep a).2
      | one => intro a; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro a
        rcases ih2 a with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 a) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro a
        rcases ih (f⁻¹ a) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (f⁻¹ a).succ = a.succ := by simpa using h
        rw [← h', perm_inv_apply g]
    have hreach0 : ∀ i : Fin m, ∃ g ∈ G, g 0 = i.succ := by
      intro i
      rcases htr_yz u i with ⟨g0, hg0, hgi⟩
      rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
      exact ⟨g * y', G.mul_mem hg hy', by simp [h0u, hgg, hgi]⟩
    intro i j
    have h0i : ∃ g ∈ G, g 0 = i := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 i
    have h0j : ∃ g ∈ G, g 0 = j := Fin.cases ⟨1, G.one_mem, rfl⟩ hreach0 j
    rcases h0i with ⟨gi, hgi, hi⟩
    rcases h0j with ⟨gj, hgj, hj⟩
    exact ⟨gj * gi⁻¹, G.mul_mem hgj (G.inv_mem hgi), by simp [← hi, hj]⟩
  have hny : ¬ (ext0 y).SameCycle u.succ 0 := ext0_not_sameCycle_zero y u
  have hnz : ¬ (ext0 z).SameCycle u.succ 0 := ext0_not_sameCycle_zero z u
  have hfx : fullCycleType x' = fullCycleType x + {1} := by
    have htinv : t = t⁻¹ := by simp [t]
    rw [show x' = t * ext0 x * t⁻¹ by rw [← htinv], fullCycleType_conj, ext0_fullCycleType]
  have hfy : fullCycleType y' + {oL y u} = fullCycleType y + {oL y u + 1} := by
    have h := fullCycleType_swap_mul (ext0 y) hny
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL y u, 1} : Multiset ℕ) = {oL y u} + {1} := rfl
    rw [hpair] at h
    simpa [y', t, add_assoc, add_comm, add_left_comm] using h
  have hfz : fullCycleType z' + {oL z u} = fullCycleType z + {oL z u + 1} := by
    have h := fullCycleType_mul_swap (ext0 z) hnz
    rw [ext0_fullCycleType, ext0_oL_succ, ext0_oL_zero] at h
    have hpair : ({oL z u, 1} : Multiset ℕ) = {oL z u} + {1} := rfl
    rw [hpair] at h
    simpa [z', t, add_assoc, add_comm, add_left_comm] using h
  refine ⟨hmul, htr', hfx, hfy, hfz, ?_, ?_, ?_, ?_⟩
  · intro e hne
    have h1 : ¬ (ext0 y).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ y u e).mp h)
    have h2 : ¬ (ext0 y).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero y e h.symm
    refine ⟨by rw [oL_swap_mul_other (ext0 y) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_swap_mul (ext0 y) hny e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 y).SameCycle u.succ e.succ := (ext0_sameCycle_succ y u e).mpr hse
    have hsc : y'.SameCycle u.succ e.succ :=
      (sameCycle_swap_mul (ext0 y) hny e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_swap_mul_left (ext0 y) hny, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]
  · intro e hne
    have h1 : ¬ (ext0 z).SameCycle u.succ e.succ := fun h =>
      hne ((ext0_sameCycle_succ z u e).mp h)
    have h2 : ¬ (ext0 z).SameCycle (0 : Fin (m + 1)) e.succ := fun h =>
      ext0_not_sameCycle_zero z e h.symm
    refine ⟨by rw [oL_mul_swap_other (ext0 z) h1 h2, ext0_oL_succ], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext0 z) hnz e.succ).mp hsc with ha | hb
    · exact h1 ha
    · exact h2 hb
  · intro e hse
    have h1 : (ext0 z).SameCycle u.succ e.succ := (ext0_sameCycle_succ z u e).mpr hse
    have hsc : z'.SameCycle u.succ e.succ :=
      (sameCycle_mul_swap (ext0 z) hnz e.succ).mpr (Or.inl h1)
    refine ⟨?_, hsc⟩
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left (ext0 z) hnz, ext0_oL_succ, ext0_oL_zero,
      oL_of_sameCycle hse]

private def HasMultiTree (d : ℕ) (b c : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (g : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    oL x g = b.card + c.card - 1 ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    (∀ u : Fin d, ∃ w : Fin d, y.SameCycle u w ∧ x.SameCycle g (y w)) ∧
    (∀ u : Fin d, ∃ w : Fin d, z.SameCycle u w ∧ x.SameCycle g (y w))

private lemma multiTree_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d' b c := by
  subst h; exact ht

private lemma multiTree_symm {d : ℕ} {b c : Multiset ℕ}
    (ht : HasMultiTree d b c) : HasMultiTree d c b := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with hs | hs | hs <;> rw [hs]
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv y ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
      · exact inv_inv z ▸ Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
    intro i j
    rcases htr i j with ⟨p, hp, hij⟩
    exact ⟨p, hsub hp, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ w : Fin d, x⁻¹.SameCycle g (z⁻¹ w) ↔ x.SameCycle g (y w) := by
    intro w
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun h => h.trans ⟨-1, by simp⟩, fun h => h.trans ⟨1, rfl⟩⟩
  have hgoL_inv : oL x⁻¹ g = oL x g := by
    simp only [oL]; congr 1; ext v; simp only [mem_orbSet]; exact sameCycle_inv_iff x g v
  refine ⟨x⁻¹, z⁻¹, y⁻¹, g, hxyz', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hgoL_inv, hgoL, add_comm]
  · rw [fullCycleType_inv, hfx, add_comm]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · intro u; rcases hzf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff z u w).mpr hw1, (hface_iff w).mpr hw2⟩
  · intro u; rcases hyf u with ⟨w, hw1, hw2⟩
    exact ⟨w, (sameCycle_inv_iff y u w).mpr hw1, (hface_iff w).mpr hw2⟩

private lemma multiTree_base_one : HasMultiTree 1 {1} {1} := by
  refine ⟨1, 1, 1, 0, by simp, fun i j => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩,
    ?_, ?_, ?_, ?_,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩,
    fun u => ⟨0, by rw [Subsingleton.elim u 0], by simp⟩⟩
  · simp [oL, orbSet_eq_singleton (rfl : (1 : Perm (Fin 1)) 0 = 0)]
  · simp [fullCycleType]
  · simp [fullCycleType]
  · simp [fullCycleType]

private lemma multiTree_opA_iter (r : ℕ) :
    ∀ {d k s1 s2 : ℕ} {b c : Multiset ℕ},
    k ≤ d →
    (∃ (x y z : Perm (Fin d)) (g u : Fin d),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d - k) 1 ∧
      fullCycleType y = s1 ::ₘ b ∧ fullCycleType z = s2 ::ₘ c ∧
      oL y u = s1 ∧ oL z u = s2 ∧
      (∀ v : Fin d, ∃ w : Fin d, y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin d, ∃ w : Fin d, z.SameCycle v w ∧ x.SameCycle g (y w))) →
    ∃ (x y z : Perm (Fin (d + r))) (g u : Fin (d + r)),
      x * y * z = 1 ∧ Transitive x y z ∧
      oL x g = k ∧
      fullCycleType x = k ::ₘ Multiset.replicate (d + r - k) 1 ∧
      fullCycleType y = (s1 + r) ::ₘ b ∧ fullCycleType z = (s2 + r) ::ₘ c ∧
      oL y u = s1 + r ∧ oL z u = s2 + r ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), y.SameCycle v w ∧ x.SameCycle g (y w)) ∧
      (∀ v : Fin (d + r), ∃ w : Fin (d + r), z.SameCycle v w ∧ x.SameCycle g (y w)) := by
  induction r with
  | zero => intro d k s1 s2 b c _ h; simpa using h
  | succ r ih =>
    intro d k s1 s2 b c hk h0
    rcases ih hk h0 with ⟨x, y, z, g, u, hxyz, htr, hgoL, hfx, hfy, hfz, hyu, hzu, hyf, hzf⟩
    rcases lift_opA hxyz htr u with ⟨hxyz', htr', hfx', hfy', hfz', _, hy_sc, _, hz_sc⟩
    let t := swap u.succ (0 : Fin (d + r + 1))
    let x' := t * ext0 x * t
    let y' := t * ext0 y
    let z' := ext0 z * t
    let g' := t g.succ
    have hsc_x' : ∀ a b : Fin (d + r + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (t a) (t b) := by
      intro a b
      have hconj : x' = t * ext0 x * t⁻¹ := by simp [x', t]
      rw [hconj]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply] at hn
        have h2 := congrArg t hn
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti] at h2
        simpa [t] using h2
      · rintro ⟨n, hn⟩
        refine ⟨n, ?_⟩
        have h1 : (t * ext0 x * t⁻¹) ^ n = t * (ext0 x) ^ n * t⁻¹ := conj_zpow
        rw [h1, Perm.mul_apply, Perm.mul_apply]
        have hti : t⁻¹ a = t a := by simp [t]
        rw [hti, hn]; simp [t]
    have hgoL' : oL x' g' = k := by
      have hcard : (orbSet x' g').card = (orbSet (ext0 x) g.succ).card := by
        refine Finset.card_bij (fun a _ => t a) ?_ ?_ ?_
        · intro a ha; rw [mem_orbSet] at ha ⊢; rw [hsc_x'] at ha; simpa [g', t] using ha
        · intro a1 _ a2 _ h; exact t.injective h
        · intro b hb; rw [mem_orbSet] at hb
          refine ⟨t b, ?_, by simp [t]⟩
          rw [mem_orbSet, hsc_x']; simpa [g', t] using hb
      rw [oL, hcard, ← oL, ext0_oL_succ, hgoL]
    have hfx'' : fullCycleType x' = k ::ₘ Multiset.replicate (d + (r + 1) - k) 1 := by
      change fullCycleType (t * ext0 x * t) = _
      rw [hfx', hfx]
      have hrep : Multiset.replicate (d + r - k) 1 + {1} = Multiset.replicate (d + (r + 1) - k) 1 := by
        rw [add_comm, Multiset.singleton_add, ← Multiset.replicate_succ]; congr 1; omega
      rw [Multiset.cons_add, hrep]
    have hfy'' : fullCycleType y' = (s1 + (r + 1)) ::ₘ b := by
      rw [hfy, hyu] at hfy'
      have h1 : fullCycleType y' + {s1 + r} = (s1 + (r + 1)) ::ₘ b + {s1 + r} := by
        rw [hfy', show s1 + r + 1 = s1 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hfz'' : fullCycleType z' = (s2 + (r + 1)) ::ₘ c := by
      rw [hfz, hzu] at hfz'
      have h1 : fullCycleType z' + {s2 + r} = (s2 + (r + 1)) ::ₘ c + {s2 + r} := by
        rw [hfz', show s2 + r + 1 = s2 + (r + 1) by omega]
        simp only [← Multiset.singleton_add]; abel
      exact add_right_cancel h1
    have hy_face_lift : ∀ e : Fin (d + r), x.SameCycle g (y e) → x'.SameCycle g' (y' e.succ) := by
      intro e he
      rw [hsc_x']
      have h1 : t g' = g.succ := by simp [g', t]
      have h2 : t (y' e.succ) = (y e).succ := by simp [y', t, ext0_succ]
      rw [h1, h2, ext0_sameCycle_iff]; exact he
    have h0_y : y'.SameCycle 0 u.succ := ⟨1, by simp [y', t, ext0_zero]⟩
    have h0_z : z'.SameCycle u.succ 0 := ⟨1, by simp [z', t, ext0_zero]⟩
    refine ⟨x', y', z', g', u.succ, hxyz', htr', hgoL', hfx'', hfy'', hfz'',
      by rw [(hy_sc u (SameCycle.refl _ _)).1, hyu]; omega,
      by rw [(hz_sc u (SameCycle.refl _ _)).1, hzu]; omega, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hyf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_y.trans ((sameCycle_swap_zero_mul_iff y u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hyf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_swap_zero_mul_iff y u e w).mpr hw1, hy_face_lift w hw2⟩
    · intro v
      refine Fin.cases ?_ (fun e => ?_) v
      · rcases hzf u with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, h0_z.symm.trans ((sameCycle_mul_swap_zero_iff z u u w).mpr hw1), hy_face_lift w hw2⟩
      · rcases hzf e with ⟨w, hw1, hw2⟩
        exact ⟨w.succ, (sameCycle_mul_swap_zero_iff z u e w).mpr hw1, hy_face_lift w hw2⟩

private lemma multiTree_attach_white {d m y0 : ℕ} {b c : Multiset ℕ}
    (hm : 1 ≤ m) (hmy : m < y0) (hk_le : b.card + c.card ≤ d)
    (ht : HasMultiTree d b ((y0 - m) ::ₘ c)) :
    HasMultiTree (d + m) (m ::ₘ b) (y0 ::ₘ c) := by
  rcases ht with ⟨x, y, z, g, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  have hmem : y0 - m ∈ fullCycleType z := by rw [hfz]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType hmem with ⟨u0, hu0⟩
  rcases hzf u0 with ⟨u, hu_sc, hu_face⟩
  have hu_oL : oL z u = y0 - m := by rw [← oL_of_sameCycle hu_sc, hu0]
  have hxu_oL : oL x (y u) = b.card + ((y0 - m) ::ₘ c).card - 1 := by
    rw [← oL_of_sameCycle hu_face, hgoL]
  rcases lift_opB hxyz htr u with ⟨hxyz1, htr1, hfx1, hfy1, hfz1, hy0, hz0, hz_sc0, _, _, hy_sc1⟩
  let x1 := ext0 x * swap (y u).succ (0 : Fin (d + 1))
  let y1 := ext0 y
  let z1 := swap u.succ (0 : Fin (d + 1)) * ext0 z
  let g1 : Fin (d + 1) := g.succ
  have hk_eq : b.card + ((y0 - m) ::ₘ c).card - 1 = b.card + c.card := by simp
  have hgoL1 : oL x1 g1 = b.card + c.card + 1 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    rw [oL_of_sameCycle hsc_gu]
    have hns : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
    have ho := oL_mul_swap_left (ext0 x) hns
    rw [ext0_oL_succ, ext0_oL_zero, hxu_oL, hk_eq] at ho; exact ho
  have hfx1' : fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 := by
    rw [hfx, hxu_oL, hk_eq] at hfx1
    have h1 : fullCycleType x1 + {b.card + c.card} =
        ((b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1) + {b.card + c.card} := by
      rw [hfx1]
      have hrep : d + 1 - (b.card + c.card + 1) = d - (b.card + c.card) := by omega
      rw [hrep]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hfy1' : fullCycleType y1 = 1 ::ₘ b := by
    rw [hfy1, hfy, add_comm, Multiset.singleton_add]
  have hfz1' : fullCycleType z1 = (y0 - m + 1) ::ₘ c := by
    rw [hfz, hu_oL] at hfz1
    have h1 : fullCycleType z1 + {y0 - m} = (y0 - m + 1) ::ₘ c + {y0 - m} := by
      rw [hfz1]; simp only [← Multiset.singleton_add]; abel
    exact add_right_cancel h1
  have hx1_g0 : x1.SameCycle g1 0 := by
    have hsc_gu : x1.SameCycle g1 (y u).succ := (sameCycle_mul_swap_zero_iff x (y u) g (y u)).mpr hu_face
    exact hsc_gu.trans ⟨1, by simp [x1, ext0_zero]⟩
  have hyf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hyf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (ext0_sameCycle_iff y e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hzf1 : ∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w) := by
    intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · exact ⟨0, SameCycle.refl _ _, by simpa [y1, ext0_zero] using hx1_g0⟩
    · rcases hzf e with ⟨w, hw1, hw2⟩
      exact ⟨w.succ, (sameCycle_swap_zero_mul_iff z u e w).mpr hw1,
        by simpa [y1, ext0_succ] using (sameCycle_mul_swap_zero_iff x (y u) g (y w)).mpr hw2⟩
  have hbase1 : ∃ (x1 y1 z1 : Perm (Fin (d + 1))) (g1 u1 : Fin (d + 1)),
      x1 * y1 * z1 = 1 ∧ Transitive x1 y1 z1 ∧
      oL x1 g1 = b.card + c.card + 1 ∧
      fullCycleType x1 = (b.card + c.card + 1) ::ₘ Multiset.replicate (d + 1 - (b.card + c.card + 1)) 1 ∧
      fullCycleType y1 = 1 ::ₘ b ∧ fullCycleType z1 = (y0 - m + 1) ::ₘ c ∧
      oL y1 u1 = 1 ∧ oL z1 u1 = y0 - m + 1 ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), y1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) ∧
      (∀ v : Fin (d + 1), ∃ w : Fin (d + 1), z1.SameCycle v w ∧ x1.SameCycle g1 (y1 w)) :=
    ⟨x1, y1, z1, g1, 0, hxyz1, htr1, hgoL1, hfx1', hfy1', hfz1', hy0, by rw [hz0, hu_oL], hyf1, hzf1⟩
  rcases multiTree_opA_iter (m - 1) (by omega) hbase1 with
    ⟨xf, yf, zf, gf, _, hxyzf, htrf, hgoLf, hfxf, hfyf, hfzf, _, _, hyff, hzff⟩
  have hdim : d + 1 + (m - 1) = d + m := by omega
  have h1m : 1 + (m - 1) = m := by omega
  have hy0m : y0 - m + 1 + (m - 1) = y0 := by omega
  have hcard_eq : (m ::ₘ b).card + (y0 ::ₘ c).card - 1 = b.card + c.card + 1 := by simp; omega
  rw [h1m] at hfyf; rw [hy0m] at hfzf
  exact multiTree_cast hdim ⟨xf, yf, zf, gf, hxyzf, htrf, by rw [hcard_eq]; exact hgoLf,
    by rw [hcard_eq]; exact hfxf, hfyf, hfzf, hyff, hzff⟩

private lemma multiTree_inflate {d g : ℕ} {b c : Multiset ℕ} (_hd : 1 ≤ d) (hg : 1 ≤ g)
    (ht : HasMultiTree d b c) :
    HasMultiTree (d * g) (b.map (g * ·)) (c.map (g * ·)) := by
  by_cases hg1 : g = 1
  · subst hg1; simp only [mul_one, one_mul, Multiset.map_id']; exact ht
  have hg2 : 2 ≤ g := by omega
  rcases ht with ⟨x, y, z, gf, hxyz, htr, hgoL, hfx, hfy, hfz, hyf, hzf⟩
  let z0 : Fin g := ⟨0, by omega⟩
  let glast : Fin g := ⟨g - 1, by omega⟩
  have hnot0 : ¬ (0 < z0.val) := by change ¬ (0 < 0); omega
  have hnot_glast : ¬ (glast.val + 1 < g) := by change ¬ (g - 1 + 1 < g); omega
  let Xp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if p.2 = z0 then (x p.1, z0) else p
      invFun := fun p => if p.2 = z0 then (x⁻¹ p.1, z0) else p
      left_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk]
      right_inv := fun ⟨e, k⟩ => by by_cases hk : k = z0 <;> simp [hk] }
  let Yp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (y p.1, z0)
      invFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (y⁻¹ p.1, glast)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_inv_apply, hkl]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_apply_inv, hkz] }
  let Zp : Perm (Fin d × Fin g) :=
    { toFun := fun p => if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩) else (z p.1, glast)
      invFun := fun p => if h : p.2.val + 1 < g then (p.1, ⟨p.2.val + 1, h⟩) else (z⁻¹ p.1, z0)
      left_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : 0 < k.val
        · have hlt : k.val - 1 + 1 < g := by omega
          rw [dif_pos hk]; dsimp only
          rw [dif_pos hlt]
          exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
        · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot_glast, perm_inv_apply, hkz]
      right_inv := fun ⟨e, k⟩ => by
        dsimp only
        by_cases hk : k.val + 1 < g
        · rw [dif_pos hk]; dsimp only
          rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)]
          exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
        · have hkl : k = glast := Fin.ext (by change k.val = g - 1; omega)
          rw [dif_neg hk]; dsimp only
          rw [dif_neg hnot0, perm_apply_inv, hkl] }
  have hXYZ : Xp * Yp * Zp = 1 := by
    apply Equiv.ext; rintro ⟨e, k⟩
    change Xp (Yp (Zp (e, k))) = (e, k)
    by_cases hk : 0 < k.val
    · have hZp_v : Zp (e, k) = (e, ⟨k.val - 1, by omega⟩) := by simp [Zp, hk]
      have hlt : k.val - 1 + 1 < g := by omega
      have hkeq : (⟨k.val - 1 + 1, hlt⟩ : Fin g) = k := Fin.ext (by change k.val - 1 + 1 = k.val; omega)
      have hYp_v : Yp (e, ⟨k.val - 1, by omega⟩) = (e, k) := by
        change (if h : k.val - 1 + 1 < g then (e, ⟨k.val - 1 + 1, h⟩) else (y e, z0)) = (e, k)
        rw [dif_pos hlt, hkeq]
      have hne0 : k ≠ z0 := fun h => by have := congrArg Fin.val h; change k.val = 0 at this; omega
      have hXp_v : Xp (e, k) = (e, k) := by simp [Xp, hne0]
      rw [hZp_v, hYp_v, hXp_v]
    · have hkz : k = z0 := Fin.ext (by change k.val = 0; omega)
      have hZp_v : Zp (e, k) = (z e, glast) := by simp [Zp, hk]
      have hYp_v : Yp (z e, glast) = (y (z e), z0) := by
        change (if h : glast.val + 1 < g then (z e, ⟨glast.val + 1, h⟩) else (y (z e), z0)) = _
        rw [dif_neg hnot_glast]
      have hXp_v : Xp (y (z e), z0) = (x (y (z e)), z0) := by simp [Xp]
      have hxyz_e : x (y (z e)) = e := by
        have := congrArg (fun p : Perm (Fin d) => p e) hxyz
        simpa [Perm.mul_apply] using this
      rw [hZp_v, hYp_v, hXp_v, hxyz_e, hkz]
  have hYp_pow : ∀ (e : Fin d) (j : ℕ) (hj : j < g), (Yp ^ j) (e, z0) = (e, ⟨j, hj⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [z0]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      simp only [Yp, Equiv.coe_fn_mk, hj, ↓reduceDIte]
  have hYp_g : ∀ e : Fin d, (Yp ^ g) (e, z0) = (y e, z0) := by
    intro e
    have hpow : Yp ^ g = Yp * Yp ^ (g - 1) := by rw [← pow_succ', Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply, hYp_pow e (g - 1) (by omega)]
    have hnot : ¬ (g - 1 + 1 < g) := by omega
    simp only [Yp, Equiv.coe_fn_mk, hnot, ↓reduceDIte]
  have hYp_mg : ∀ (e : Fin d) (n : ℤ), (Yp ^ (n * (g : ℤ))) (e, z0) = ((y ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hYp_g ((y ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hYp_g, perm_apply_inv]
  have hZp_pow_down : ∀ (e : Fin d) (j : ℕ), j < g → (Zp ^ j) (e, glast) = (e, ⟨g - 1 - j, by omega⟩) := by
    intro e j
    induction j with
    | zero => intro _; simp [glast]
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply, ih (by omega)]
      have hpos : 0 < g - 1 - j := by omega
      simp only [Zp, Equiv.coe_fn_mk, hpos, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1 = g - 1 - (j + 1); omega))
  have hZp_g : ∀ e : Fin d, (Zp ^ g) (e, z0) = (z e, z0) := by
    intro e
    have hpow : Zp ^ g = Zp ^ (g - 1) * Zp := by rw [← pow_succ, Nat.sub_add_cancel hg]
    rw [hpow, Perm.mul_apply]
    have hz_step : Zp (e, z0) = (z e, glast) := by
      simp only [Zp, Equiv.coe_fn_mk, hnot0, ↓reduceDIte]
    rw [hz_step, hZp_pow_down (z e) (g - 1) (by omega)]
    exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1) = 0; omega))
  have hZp_mg : ∀ (e : Fin d) (n : ℤ), (Zp ^ (n * (g : ℤ))) (e, z0) = ((z ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : ((n : ℤ) + 1) * (g : ℤ) = (g : ℤ) + (n : ℤ) * (g : ℤ) := by ring
      have h2 : (n : ℤ) + 1 = 1 + (n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_one, Perm.mul_apply, zpow_natCast]
      exact hZp_g ((z ^ (n : ℤ)) e)
    | pred n ih =>
      have h1 : (-(n : ℤ) - 1) * (g : ℤ) = -(g : ℤ) + (-(n : ℤ)) * (g : ℤ) := by ring
      have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ) := by ring
      rw [h1, zpow_add, Perm.mul_apply, ih, h2, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_neg]
      rw [Perm.inv_eq_iff_eq, zpow_natCast, hZp_g, perm_apply_inv]
  have hYp_sc_k : ∀ (e : Fin d) (k : Fin g), Yp.SameCycle (e, z0) (e, k) := fun e k =>
    ⟨k.val, by simpa using hYp_pow e k.val k.isLt⟩
  have hZp_sc_k : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, glast) (e, k) := fun e k =>
    ⟨((g - 1 - k.val : ℕ) : ℤ), by
      rw [zpow_natCast]
      have h := hZp_pow_down e (g - 1 - k.val) (by omega)
      have heq : (⟨g - 1 - (g - 1 - k.val), by omega⟩ : Fin g) = k := Fin.ext (by change g - 1 - (g - 1 - k.val) = k.val; omega)
      simpa [heq] using h⟩
  have hYp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Yp.SameCycle (e1, k1) (e2, k2) ↔ y.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hred : Yp.SameCycle (e1, k1) (e2, k2) ↔ Yp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hYp_sc_k e1 k1).trans (h.trans (hYp_sc_k e2 k2).symm),
       fun h => (hYp_sc_k e1 k1).symm.trans (h.trans (hYp_sc_k e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hYp_mg] at hm
      have hrn : r = (r.toNat : ℤ) := (Int.toNat_of_nonneg hr0).symm
      rw [hrn, zpow_natCast, hYp_pow ((y ^ q) e1) r.toNat (by omega)] at hm
      have h1 : (y ^ q) e1 = e2 := congrArg Prod.fst hm
      exact ⟨q, h1⟩
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hYp_mg, hn]⟩
  have hZp_sc_iff : ∀ (e1 e2 : Fin d) (k1 k2 : Fin g), Zp.SameCycle (e1, k1) (e2, k2) ↔ z.SameCycle e1 e2 := by
    intro e1 e2 k1 k2
    have hsc0 : ∀ (e : Fin d) (k : Fin g), Zp.SameCycle (e, z0) (e, k) := fun e k =>
      (hZp_sc_k e z0).symm.trans (hZp_sc_k e k)
    have hred : Zp.SameCycle (e1, k1) (e2, k2) ↔ Zp.SameCycle (e1, z0) (e2, z0) :=
      ⟨fun h => (hsc0 e1 k1).trans (h.trans (hsc0 e2 k2).symm),
       fun h => (hsc0 e1 k1).symm.trans (h.trans (hsc0 e2 k2))⟩
    rw [hred]
    constructor
    · rintro ⟨m, hm⟩
      let q : ℤ := m / (g : ℤ)
      let r : ℤ := m % (g : ℤ)
      have hm_eq : m = r + q * (g : ℤ) := by
        have := Int.emod_add_mul_ediv m (g : ℤ); linarith
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by positivity)
      have hrg : r < (g : ℤ) := Int.emod_lt_of_pos m (by positivity)
      rw [hm_eq, zpow_add, Perm.mul_apply, hZp_mg] at hm
      by_cases hr_zero : r = 0
      · rw [hr_zero, zpow_zero, Perm.coe_one, id_eq] at hm
        exact ⟨q, congrArg Prod.fst hm⟩
      · have hr1 : r = (r.toNat - 1 : ℕ) + 1 := by omega
        have hr_lt : r.toNat - 1 < g := by omega
        rw [hr1, zpow_add_one, Perm.mul_apply] at hm
        have hz_s : Zp ((z ^ q) e1, z0) = (z ((z ^ q) e1), glast) := by simp [Zp, z0]
        rw [hz_s, zpow_natCast, hZp_pow_down (z ((z ^ q) e1)) (r.toNat - 1) hr_lt] at hm
        have h2 := congrArg (fun p : Fin d × Fin g => p.2.val) hm
        simp [z0] at h2; omega
    · rintro ⟨n, hn⟩
      exact ⟨n * (g : ℤ), by rw [hZp_mg, hn]⟩
  have hXp_pow : ∀ (e : Fin d) (n : ℤ), (Xp ^ n) (e, z0) = ((x ^ n) e, z0) := by
    intro e n
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + (n : ℤ) by ring, zpow_add, zpow_one, Perm.mul_apply, ih,
        zpow_add, zpow_one, Perm.mul_apply]
      simp [Xp]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Perm.mul_apply]
      rw [Perm.inv_eq_iff_eq]; simp [Xp]
  have hXp_sc0 : ∀ (e1 e2 : Fin d) (k : Fin g), Xp.SameCycle (e1, z0) (e2, k) ↔ k = z0 ∧ x.SameCycle e1 e2 := by
    intro e1 e2 k
    constructor
    · rintro ⟨n, hn⟩; rw [hXp_pow] at hn
      exact ⟨(congrArg Prod.snd hn).symm, ⟨n, congrArg Prod.fst hn⟩⟩
    · rintro ⟨rfl, ⟨n, hn⟩⟩; exact ⟨n, by rw [hXp_pow, hn]⟩
  have hXp_fix : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → Xp (e, k) = (e, k) := fun e k hk => by simp [Xp, hk]
  let φ : Fin d × Fin g ≃ Fin (d * g) := finProdFinEquiv
  let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d * g)) :=
    MulEquiv.mk φ.permCongr (fun a b => by apply Equiv.ext; intro u; simp [Equiv.permCongr_apply])
  have hΦ_apply : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g), Φ P (φ u) = φ (P u) := fun P u => by
    simp [Φ, Equiv.permCongr_apply]
  let X := Φ Xp
  let Y := Φ Yp
  let Z := Φ Zp
  have hXYZ' : X * Y * Z = 1 := by
    change Φ Xp * Φ Yp * Φ Zp = 1
    rw [← map_mul, ← map_mul, hXYZ, map_one]
  have htr' : Transitive X Y Z := by
    rw [transitive_iff_yz hXYZ']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({Y, Z} : Set (Perm (Fin (d * g))))
    have hY_mem : Y ∈ G := Subgroup.subset_closure (by simp)
    have hZ_mem : Z ∈ G := Subgroup.subset_closure (by simp)
    have hlift_k : ∀ (e : Fin d) (k : Fin g), ∃ p ∈ G, p (φ (e, z0)) = φ (e, k) := fun e k =>
      ⟨Y ^ k.val, G.pow_mem hY_mem _, by
        change (Φ Yp ^ k.val) (φ (e, z0)) = φ (e, k)
        rw [← map_pow, hΦ_apply, hYp_pow e k.val k.isLt]⟩
    have hlift_yz : ∀ p0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ e : Fin d, ∃ p ∈ G, p (φ (e, z0)) = φ (p0 e, z0) := by
      intro p0 hp0
      induction hp0 using Subgroup.closure_induction with
      | mem s hs =>
        intro e; rcases hs with rfl | rfl
        · exact ⟨Y ^ g, G.pow_mem hY_mem _, by
            change (Φ Yp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hYp_g]⟩
        · exact ⟨Z ^ g, G.pow_mem hZ_mem _, by
            change (Φ Zp ^ g) (φ (e, z0)) = _
            rw [← map_pow, hΦ_apply, hZp_g]⟩
      | one => intro e; exact ⟨1, G.one_mem, rfl⟩
      | mul a b _ _ iha ihb =>
        intro e; rcases ihb e with ⟨pb, hpb, hb⟩; rcases iha (b e) with ⟨pa, hpa, ha⟩
        exact ⟨pa * pb, G.mul_mem hpa hpb, by rw [Perm.mul_apply, hb, ha]; rfl⟩
      | inv a _ iha =>
        intro e; rcases iha (a⁻¹ e) with ⟨pa, hpa, ha⟩
        refine ⟨pa⁻¹, G.inv_mem hpa, ?_⟩
        rw [Perm.inv_eq_iff_eq]; simpa using ha.symm
    intro i j
    rcases φ.surjective i with ⟨⟨ei, ki⟩, rfl⟩
    rcases φ.surjective j with ⟨⟨ej, kj⟩, rfl⟩
    rcases hlift_k ei ki with ⟨p1, hp1, h1⟩
    rcases htr_yz ei ej with ⟨p0, hp0, h0⟩
    rcases hlift_yz p0 hp0 ei with ⟨p2, hp2, h2⟩
    rcases hlift_k ej kj with ⟨p3, hp3, h3⟩
    refine ⟨p3 * p2 * p1⁻¹, G.mul_mem (G.mul_mem hp3 hp2) (G.inv_mem hp1), ?_⟩
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq.mpr h1.symm, h2, h0, h3]
  have hsc_congr : ∀ (P : Perm (Fin d × Fin g)) (u v : Fin d × Fin g),
      (Φ P).SameCycle (φ u) (φ v) ↔ P.SameCycle u v := by
    intro P u v
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply] at hn; exact φ.injective hn
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [← map_zpow, hΦ_apply, hn]
  have hoL_congr : ∀ (P : Perm (Fin d × Fin g)) (u : Fin d × Fin g),
      oL (Φ P) (φ u) = oL P u := by
    intro P u
    simp only [oL]
    refine Finset.card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
    · intro a ha; rw [mem_orbSet] at ha ⊢
      have := (hsc_congr P u (φ.symm a)).mp (by simpa using ha); exact this
    · intro a1 _ a2 _ h; exact φ.symm.injective h
    · intro v hv; refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
      rw [mem_orbSet, hsc_congr]; exact mem_orbSet.mp hv
  have hoL_Y : ∀ (e : Fin d) (k : Fin g), oL Yp (e, k) = g * oL y e := by
    intro e k
    have horb : orbSet Yp (e, k) = orbSet y e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hYp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_Z : ∀ (e : Fin d) (k : Fin g), oL Zp (e, k) = g * oL z e := by
    intro e k
    have horb : orbSet Zp (e, k) = orbSet z e ×ˢ Finset.univ := by
      ext ⟨e', k'⟩; simp [mem_orbSet, hZp_sc_iff]
    rw [oL, horb, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm, ← oL]
  have hoL_X0 : ∀ e : Fin d, oL Xp (e, z0) = oL x e := by
    intro e
    simp only [oL]
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨e', k'⟩ h; rw [mem_orbSet, hXp_sc0] at h; exact mem_orbSet.mpr h.2
    · intro ⟨e1, k1⟩ h1 ⟨e2, k2⟩ h2 heq
      rw [mem_orbSet, hXp_sc0] at h1 h2
      exact Prod.ext heq (h1.1.trans h2.1.symm)
    · intro e' he'; exact ⟨(e', z0), mem_orbSet.mpr ((hXp_sc0 e e' z0).mpr ⟨rfl, mem_orbSet.mp he'⟩), rfl⟩
  have hoL_Xk : ∀ (e : Fin d) (k : Fin g), k ≠ z0 → oL Xp (e, k) = 1 := fun e k hk =>
    (oL_eq_one_iff Xp (e, k)).mpr (hXp_fix e k hk)
  have hmap_fct : ∀ (P : Perm (Fin d × Fin g)) (p : Perm (Fin d)),
      (∀ e k, oL P (e, k) = g * oL p e) →
      fullCycleType (Φ P) = (fullCycleType p).map (g * ·) := by
    intro P p hoL_P
    classical
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have h1 : (fullCycleType (Φ P)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
      have h2 : ((fullCycleType p).map (g * ·)).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, hq, h0⟩
        rcases exists_mem_oL_of_mem_fullCycleType hq with ⟨u, hu⟩
        have hq_pos : 0 < q := hu ▸ oL_pos p u
        exact (Nat.mul_pos (by omega : 0 < g) hq_pos).ne' h0)
      rw [h1, h2]
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [mul_count_fullCycleType]
    have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL (Φ P) u = m)).card =
        (Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m)).card := by
      refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
      · intro u hu; rw [Finset.mem_filter] at hu ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h1 := hoL_P (φ.symm u).1 (φ.symm u).2
        rw [Prod.mk.eta] at h1
        rw [← h1, ← hoL_congr, Equiv.apply_symm_apply]
        exact hu.2
      · intro u1 _ u2 _ h; exact φ.symm.injective h
      · intro v hv; rw [Finset.mem_filter] at hv
        refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        rw [hoL_congr, hoL_P]; exact hv.2
    rw [hcard_eq]
    by_cases hdvd : g ∣ m
    · rcases hdvd with ⟨q, rfl⟩
      have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = g * q) =
          (Finset.univ.filter (fun e : Fin d => oL p e = q)) ×ˢ Finset.univ := by
        ext ⟨e, k⟩; simp [Nat.mul_right_inj (by omega : g ≠ 0)]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_fin, ← mul_count_fullCycleType]
      have hcnt : ((fullCycleType p).map (g * ·)).count (g * q) = (fullCycleType p).count q := by
        rw [Multiset.count_map_eq_count' (fun a => g * a) (fullCycleType p)
          (fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h) q]
      rw [hcnt]; ring
    · have hemp : Finset.univ.filter (fun u : Fin d × Fin g => g * oL p u.1 = m) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro ⟨e, k⟩ _ h; exact hdvd ⟨oL p e, h.symm⟩
      have hcnt0 : ((fullCycleType p).map (g * ·)).count m = 0 := Multiset.count_eq_zero.mpr (fun h => by
        rcases Multiset.mem_map.mp h with ⟨q, _, hq⟩; exact hdvd ⟨q, hq.symm⟩)
      rw [hemp, Finset.card_empty, hcnt0, mul_zero]
  have hfx' : fullCycleType X = (b.card + c.card - 1) ::ₘ Multiset.replicate (d * g - (b.card + c.card - 1)) 1 := by
    classical
    have hX_add : fullCycleType X = fullCycleType x + Multiset.replicate (d * (g - 1)) 1 := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        have h1 : (fullCycleType X).count 0 = 0 := Multiset.count_eq_zero.mpr (fun h => by
          rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        have h2 : (fullCycleType x + Multiset.replicate (d * (g - 1)) 1).count 0 = 0 := by
          simp only [Multiset.count_add, Multiset.count_replicate, one_ne_zero, ↓reduceIte, add_zero]
          exact Multiset.count_eq_zero.mpr (fun h => by
            rcases exists_mem_oL_of_mem_fullCycleType h with ⟨u, hu⟩; exact (oL_pos _ u).ne' hu)
        rw [h1, h2]
      have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      apply Nat.eq_of_mul_eq_mul_left hm_pos
      rw [mul_count_fullCycleType, Multiset.count_add, mul_add, mul_count_fullCycleType]
      have hcard_eq : (Finset.univ.filter (fun u : Fin (d * g) => oL X u = m)).card =
          (Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m)).card := by
        refine Finset.card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
        · intro u hu; rw [Finset.mem_filter] at hu ⊢
          exact ⟨Finset.mem_univ _, by rw [← hoL_congr]; simpa using hu.2⟩
        · intro u1 _ u2 _ h; exact φ.symm.injective h
        · intro v hv; rw [Finset.mem_filter] at hv
          exact ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hoL_congr]; exact hv.2⟩, φ.symm_apply_apply v⟩
      rw [hcard_eq]
      by_cases hm1 : m = 1
      · subst hm1
        have hpart : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = 1) =
            ((Finset.univ.filter (fun e : Fin d => oL x e = 1)) ×ˢ ({z0} : Finset (Fin g))) ∪
            (Finset.univ ×ˢ (Finset.univ.erase z0)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk]
        rw [hpart, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
          Finset.card_singleton, mul_one, Finset.card_univ, Fintype.card_fin,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Multiset.count_replicate_self, one_mul]
        rw [Finset.disjoint_left]; intro ⟨e, k⟩ h1 h2
        simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_erase] at h1 h2
        exact h2.2.1 h1.2
      · have hfilt : Finset.univ.filter (fun u : Fin d × Fin g => oL Xp u = m) =
            (Finset.univ.filter (fun e : Fin d => oL x e = m)) ×ˢ ({z0} : Finset (Fin g)) := by
          ext ⟨e, k⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_singleton]
          by_cases hk : k = z0
          · subst hk; simp [hoL_X0]
          · simp [hk, hoL_Xk e k hk, Ne.symm hm1]
        rw [hfilt, Finset.card_product, Finset.card_singleton, mul_one, Multiset.count_replicate,
          if_neg (Ne.symm hm1), mul_zero, add_zero]
    rw [hX_add, hfx, Multiset.cons_add, ← Multiset.replicate_add]
    congr 1
    have hkd : b.card + c.card - 1 ≤ d := by
      have h1 := congrArg Multiset.sum hfx
      have hsumx : (fullCycleType x).sum = d := by
        simp only [fullCycleType, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        have := cycleType_sum_le x; omega
      rw [hsumx] at h1; simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at h1; omega
    have : d - (b.card + c.card - 1) + d * (g - 1) = d * g - (b.card + c.card - 1) := by
      have hdg : d + d * (g - 1) = d * g := by
        calc d + d * (g - 1) = d * 1 + d * (g - 1) := by ring
          _ = d * (1 + (g - 1)) := by rw [← Nat.mul_add]
          _ = d * g := by congr 1; omega
      omega
    rw [this]
  have hcard_map : (b.map (g * ·)).card + (c.map (g * ·)).card - 1 = b.card + c.card - 1 := by simp
  refine ⟨X, Y, Z, φ (gf, z0), hXYZ', htr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_map, hoL_congr, hoL_X0, hgoL]
  · rw [hcard_map]; exact hfx'
  · rw [← hfy]; exact hmap_fct Yp y hoL_Y
  · rw [← hfz]; exact hmap_fct Zp z hoL_Z
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hyf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Yp _ _).mpr ((hYp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩
  · intro u
    rcases φ.surjective u with ⟨⟨e, k⟩, rfl⟩
    rcases hzf e with ⟨w, hw1, hw2⟩
    refine ⟨φ (w, glast), (hsc_congr Zp _ _).mpr ((hZp_sc_iff e w k glast).mpr hw1), ?_⟩
    have hYw : Y (φ (w, glast)) = φ (y w, z0) := by
      rw [show Y = Φ Yp from rfl, hΦ_apply]
      congr 1
      change (if h : glast.val + 1 < g then (w, ⟨glast.val + 1, h⟩) else (y w, z0)) = (y w, z0)
      rw [dif_neg hnot_glast]
    rw [hYw, hsc_congr, hXp_sc0]; exact ⟨rfl, hw2⟩

private lemma universal_multiTree_step_ge3 {d xb yc : ℕ} {b c : Multiset ℕ}
    (hb3 : 3 ≤ b.card) (hc3 : 3 ≤ c.card)
    (hbpos : ∀ x ∈ b, 0 < x) (hcpos : ∀ x ∈ c, 0 < x)
    (hbsum : b.sum = d) (hcsum : c.sum = d)
    (hg1 : (b + c).gcd = 1) (hle : b.card + c.card - 1 ≤ d)
    (hxb_in : xb ∈ b) (hxb_b : ∀ y ∈ b, xb ≤ y) (hxb_c : ∀ y ∈ c, xb ≤ y)
    (hyc_in : yc ∈ c) (hxb_lt : xb < yc) :
    ∃ y ∈ c, xb < y ∧
      ((b.erase xb) + ((y - xb) ::ₘ (c.erase y))).gcd * (b.card + c.card - 2) ≤ d - xb := by
  set b_rest := b.erase xb
  have hbr_sum : b_rest.sum = d - xb := by
    have := congrArg Multiset.sum (Multiset.cons_erase hxb_in)
    rw [hbsum, Multiset.sum_cons] at this
    dsimp only [b_rest]; omega
  have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
  set c1 := (yc - xb) ::ₘ (c.erase yc)
  set g1 := (b_rest + c1).gcd
  by_cases h1 : g1 * (b.card + c.card - 2) ≤ d - xb
  · exact ⟨yc, hyc_in, hxb_lt, h1⟩
  · have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
      multiset_min_le_gap (by omega) (by omega) hbsum hcsum hle hxb_b hxb_c
    have hg1_ge2 : 2 ≤ g1 := by
      have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp [c1]) (fun z hz => by
        rcases Multiset.mem_add.mp hz with h | h
        · exact hbpos z (Multiset.mem_of_mem_erase h)
        · rcases Multiset.mem_cons.mp h with rfl | h'
          · omega
          · exact hcpos z (Multiset.mem_of_mem_erase h'))
      by_contra hlt; have hg1_1 : g1 = 1 := by omega
      rw [hg1_1, one_mul] at h1; omega
    have hce_ne : c.erase yc ≠ 0 := by
      intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hyc_in] at this; simp at this; omega
    rcases Multiset.exists_mem_of_ne_zero hce_ne with ⟨y2, hy2_er⟩
    have hy2_in : y2 ∈ c := Multiset.mem_of_mem_erase hy2_er
    have hg1_dvd_br : ∀ z ∈ b_rest, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
    have hg1_dvd_c1 : ∀ z ∈ c.erase yc, g1 ∣ z := fun z hz =>
      Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
    have hg1_dvd_sub1 : g1 ∣ yc - xb := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_self _ _)))
    have hg1_ndvd_xb : ¬ g1 ∣ xb := by
      intro hdvd
      have hdvd_yc : g1 ∣ yc := by
        have : yc = (yc - xb) + xb := by omega
        rw [this]; exact Nat.dvd_add hg1_dvd_sub1 hdvd
      have hall : ∀ z ∈ b + c, g1 ∣ z := by
        intro z hz
        rcases Multiset.mem_add.mp hz with h | h
        · by_cases hzx : z = xb; rwa [hzx]; exact hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h)
        · by_cases hzy : z = yc; rwa [hzy]; exact hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h)
      have h1' : g1 ∣ (b + c).gcd := Multiset.dvd_gcd.mpr hall
      rw [hg1] at h1'; have := Nat.le_of_dvd (by decide) h1'; omega
    have hxb_lt2 : xb < y2 := by
      have hle2 : xb ≤ y2 := hxb_c y2 hy2_in
      have hne2 : y2 ≠ xb := fun h => hg1_ndvd_xb (h ▸ hg1_dvd_c1 y2 hy2_er)
      omega
    set c2 := (y2 - xb) ::ₘ (c.erase y2)
    set g2 := (b_rest + c2).gcd
    by_cases h2 : g2 * (b.card + c.card - 2) ≤ d - xb
    · exact ⟨y2, hy2_in, hxb_lt2, h2⟩
    · exfalso
      have hg2_ge2 : 2 ≤ g2 := by
        have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp [c2]) (fun z hz => by
          rcases Multiset.mem_add.mp hz with h | h
          · exact hbpos z (Multiset.mem_of_mem_erase h)
          · rcases Multiset.mem_cons.mp h with rfl | h'
            · omega
            · exact hcpos z (Multiset.mem_of_mem_erase h'))
        by_contra hlt; have hg2_1 : g2 = 1 := by omega
        rw [hg2_1, one_mul] at h2; omega
      have hg2_dvd_br : ∀ z ∈ b_rest, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))
      have hg2_dvd_c2 : ∀ z ∈ c.erase y2, g2 ∣ z := fun z hz =>
        Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem hz)))
      have hcop : Nat.Coprime g1 g2 := by
        rw [Nat.Coprime]
        apply Nat.eq_one_of_dvd_one
        set p := Nat.gcd g1 g2
        have hp1 : p ∣ g1 := Nat.gcd_dvd_left g1 g2
        have hp2 : p ∣ g2 := Nat.gcd_dvd_right g1 g2
        have hp_yc : p ∣ yc := dvd_trans hp2 (hg2_dvd_c2 yc (erase_mem_swap hyc_in hy2_er))
        have hp_xb : p ∣ xb := by
          have hsub : p ∣ yc - xb := dvd_trans hp1 hg1_dvd_sub1
          have : xb = yc - (yc - xb) := by omega
          rw [this]; exact Nat.dvd_sub hp_yc hsub
        have hall : ∀ z ∈ b + c, p ∣ z := by
          intro z hz
          rcases Multiset.mem_add.mp hz with h | h
          · by_cases hzx : z = xb; rwa [hzx]; exact dvd_trans hp1 (hg1_dvd_br z ((Multiset.mem_erase_of_ne hzx).mpr h))
          · by_cases hzy : z = yc; rwa [hzy]; exact dvd_trans hp1 (hg1_dvd_c1 z ((Multiset.mem_erase_of_ne hzy).mpr h))
        rw [← hg1]; exact Multiset.dvd_gcd.mpr hall
      have hbr_ge : b_rest.card * (g1 * g2) ≤ b_rest.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        exact Nat.le_of_dvd (hbpos z (Multiset.mem_of_mem_erase hz)) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_br z hz) (hg2_dvd_br z hz))
      set c_rem := (c.erase yc).erase y2
      have hcr_card : c_rem.card = c.card - 2 := by
        dsimp only [c_rem]
        rw [Multiset.card_erase_of_mem hy2_er, Multiset.card_erase_of_mem hyc_in]
        simp only [Nat.pred_eq_sub_one]; omega
      have hcr_ge : c_rem.card * (g1 * g2) ≤ c_rem.sum := by
        apply multiset_sum_ge_mul_card
        intro z hz
        have hz1 : z ∈ c.erase yc := Multiset.mem_of_mem_erase hz
        have hzc : z ∈ c := Multiset.mem_of_mem_erase hz1
        have hz2 : z ∈ c.erase y2 := by
          have h1' := Multiset.cons_erase hy2_er
          have h2' := Multiset.cons_erase hyc_in
          have h3' : c = y2 ::ₘ yc ::ₘ c_rem := by
            rw [← h2', ← h1', Multiset.cons_swap]
          have h4' : c.erase y2 = yc ::ₘ c_rem := by rw [h3', Multiset.erase_cons_head]
          rw [h4']; exact Multiset.mem_cons_of_mem hz
        exact Nat.le_of_dvd (hcpos z hzc) (hcop.mul_dvd_of_dvd_of_dvd (hg1_dvd_c1 z hz1) (hg2_dvd_c2 z hz2))
      have hcr_sum_le : c_rem.sum + 2 ≤ d - xb := by
        have h1' := congrArg Multiset.sum (Multiset.cons_erase hy2_er)
        have h2' := congrArg Multiset.sum (Multiset.cons_erase hyc_in)
        rw [hcsum, Multiset.sum_cons] at h2'
        rw [Multiset.sum_cons] at h1'
        have hyc_pos := hcpos yc hyc_in
        dsimp only [c_rem]; omega
      have hsum_ineq : (b.card + c.card - 3) * (g1 * g2) + 2 ≤ 2 * (d - xb) := by
        have hA : (b.card - 1) * (g1 * g2) ≤ d - xb := by rwa [hbr_card, hbr_sum] at hbr_ge
        have hB : (c.card - 2) * (g1 * g2) + 2 ≤ d - xb := by
          rw [hcr_card] at hcr_ge; omega
        have hC : (b.card + c.card - 3) * (g1 * g2) = (b.card - 1) * (g1 * g2) + (c.card - 2) * (g1 * g2) := by
          rw [← Nat.add_mul]; congr 1; omega
        omega
      have hne_g : g1 ≠ g2 := by
        intro heq
        have : g1 ∣ Nat.gcd g1 g1 := by rw [Nat.gcd_self]
        rw [Nat.Coprime, ← heq] at hcop
        rw [hcop] at this
        have := Nat.le_of_dvd (by decide) this; omega
      set mn := min g1 g2
      have hmn_pos : 0 < mn := by omega
      have h3mn : 3 * mn ≤ g1 * g2 := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          have hg2_3 : 3 ≤ g2 := by omega
          rw [hmn_eq, mul_comm 3 g1]; exact Nat.mul_le_mul_left g1 hg2_3
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          have hg1_3 : 3 ≤ g1 := by omega
          rw [hmn_eq]; exact Nat.mul_le_mul_right g2 hg1_3
      have hmn_lt : d - xb < mn * (b.card + c.card - 2) := by
        by_cases hle' : g1 ≤ g2
        · have hmn_eq : mn = g1 := min_eq_left hle'
          rw [hmn_eq]; omega
        · have hmn_eq : mn = g2 := min_eq_right (le_of_not_ge hle')
          rw [hmn_eq]; omega
      have hcontra : 3 * mn * (b.card + c.card - 3) < 2 * mn * (b.card + c.card - 2) := by
        have hL : (b.card + c.card - 3) * (3 * mn) ≤ (b.card + c.card - 3) * (g1 * g2) :=
          Nat.mul_le_mul_left _ h3mn
        have hL' : 3 * mn * (b.card + c.card - 3) = (b.card + c.card - 3) * (3 * mn) := by ring
        have hR' : 2 * mn * (b.card + c.card - 2) = 2 * (mn * (b.card + c.card - 2)) := by ring
        omega
      have hcontra2 : mn * (3 * (b.card + c.card - 3)) < mn * (2 * (b.card + c.card - 2)) := by
        calc mn * (3 * (b.card + c.card - 3)) = 3 * mn * (b.card + c.card - 3) := by ring
          _ < 2 * mn * (b.card + c.card - 2) := hcontra
          _ = mn * (2 * (b.card + c.card - 2)) := by ring
      have hcontra3 : 3 * (b.card + c.card - 3) < 2 * (b.card + c.card - 2) :=
        Nat.lt_of_mul_lt_mul_left hcontra2
      omega

private lemma universal_multiTree (n : ℕ) :
    ∀ {d : ℕ} {b c : Multiset ℕ},
    b.card + c.card = n →
    b ≠ 0 → c ≠ 0 →
    (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
    b.sum = d → c.sum = d →
    (b + c).gcd * (b.card + c.card - 1) ≤ d →
    HasMultiTree d b c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h_gcd1 : ∀ {d : ℕ} {b c : Multiset ℕ},
        b.card + c.card = n →
        b ≠ 0 → c ≠ 0 →
        (∀ x ∈ b, 0 < x) → (∀ x ∈ c, 0 < x) →
        b.sum = d → c.sum = d →
        (b + c).gcd = 1 → b.card + c.card - 1 ≤ d →
        HasMultiTree d b c := by
      intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgcd hle
      have hb_pos_c : 1 ≤ b.card := Multiset.card_pos.mpr hb0
      have hc_pos_c : 1 ≤ c.card := Multiset.card_pos.mpr hc0
      by_cases hb1 : b.card = 1
      · rcases Multiset.card_eq_one.mp hb1 with ⟨bv, rfl⟩
        have hbv : bv = d := by simpa using hbsum
        subst bv
        have hn1 : 1 + c.card = n := by simpa using hn
        by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hd1 : d = 1 := by
            have hdvd : d ∣ ({d} + {d} : Multiset ℕ).gcd := Multiset.dvd_gcd.mpr (fun x hx => by
              simp only [Multiset.mem_add, Multiset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact dvd_refl _)
            rw [hgcd] at hdvd
            have hd_pos : 0 < d := hbpos d (by simp)
            have := Nat.le_of_dvd (by decide) hdvd
            omega
          subst hd1; exact multiTree_base_one
        · rcases Multiset.exists_mem_of_ne_zero hc0 with ⟨c0, hc0_in⟩
          set c_rest := c.erase c0
          have hcr_ne : c_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hc0_in] at this; simp at this; omega
          have hcr_pos : ∀ x ∈ c_rest, 0 < x := fun x hx => hcpos x (Multiset.mem_of_mem_erase hx)
          have hcr_sum : c_rest.sum = d - c0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hc0_in)
            rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_rest]; omega
          have hc0_lt : c0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hcr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hcr_pos z hz; omega
          have hcr_card : c_rest.card = c.card - 1 := Multiset.card_erase_of_mem hc0_in
          have hgd' : ({d - c0} + c_rest).gcd * (({d - c0} : Multiset ℕ).card + c_rest.card - 1) ≤ d - c0 := by
            have h1 : c_rest.card * ({d - c0} + c_rest).gcd ≤ c_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
            simp only [Multiset.card_singleton]; rw [hcr_sum] at h1
            have : 1 + c_rest.card - 1 = c_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - c0) (b := {d - c0}) (c := c_rest)
            (by simp [hcr_card]; omega) (by simp) hcr_ne (by intro x hx; simp at hx; omega) hcr_pos
            (by simp) hcr_sum hgd'
          have hsub_s := multiTree_symm hsub
          have hcr_le : c_rest.card + (0 : Multiset ℕ).card ≤ d - c0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := c_rest) (fun z hz => hcr_pos z hz)
            simp [hcr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - c0) (m := c0) (y0 := d) (b := c_rest) (c := 0)
            (hcpos c0 hc0_in) hc0_lt hcr_le hsub_s
          have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
          rwa [Multiset.cons_erase hc0_in] at hres
      · by_cases hc1 : c.card = 1
        · rcases Multiset.card_eq_one.mp hc1 with ⟨cv, rfl⟩
          have hcv : cv = d := by simpa using hcsum
          subst cv
          have hn1 : b.card + 1 = n := by simpa using hn
          rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨b0, hb0_in⟩
          set b_rest := b.erase b0
          have hbr_ne : b_rest ≠ 0 := by
            intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hb0_in] at this; simp at this; omega
          have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hbpos x (Multiset.mem_of_mem_erase hx)
          have hbr_sum : b_rest.sum = d - b0 := by
            have := congrArg Multiset.sum (Multiset.cons_erase hb0_in)
            rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_rest]; omega
          have hb0_lt : b0 < d := by
            rcases Multiset.exists_mem_of_ne_zero hbr_ne with ⟨z, hz⟩
            have h1 := Multiset.le_sum_of_mem hz; have h2 := hbr_pos z hz; omega
          have hbr_card : b_rest.card = b.card - 1 := Multiset.card_erase_of_mem hb0_in
          have hgd' : (b_rest + {d - b0}).gcd * (b_rest.card + ({d - b0} : Multiset ℕ).card - 1) ≤ d - b0 := by
            have h1 : b_rest.card * (b_rest + {d - b0}).gcd ≤ b_rest.sum :=
              multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hbr_pos z hz)
                (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hz))))
            simp only [Multiset.card_singleton]; rw [hbr_sum] at h1
            have : b_rest.card + 1 - 1 = b_rest.card := by omega
            rw [this, mul_comm]; exact h1
          have hsub := ih (n - 1) (by omega) (d := d - b0) (b := b_rest) (c := {d - b0})
            (by simp [hbr_card]; omega) hbr_ne (by simp) hbr_pos (by intro x hx; simp at hx; omega)
            hbr_sum (by simp) hgd'
          have hbr_le : b_rest.card + (0 : Multiset ℕ).card ≤ d - b0 := by
            have := multiset_sum_ge_mul_card (m := 1) (s := b_rest) (fun z hz => hbr_pos z hz)
            simp [hbr_sum] at this ⊢; omega
          have hatt := multiTree_attach_white (d := d - b0) (m := b0) (y0 := d) (b := b_rest) (c := 0)
            (hbpos b0 hb0_in) hb0_lt hbr_le hsub
          have hres := multiTree_cast (d' := d) (by omega) hatt
          rwa [Multiset.cons_erase hb0_in] at hres
        · -- Both b.card >= 2 and c.card >= 2!
          have hb2 : 2 ≤ b.card := by omega
          have hc2 : 2 ≤ c.card := by omega
          have hcase_card2 : ∀ {b' c' : Multiset ℕ},
              b'.card = 2 → 2 ≤ c'.card → b'.card + c'.card = n →
              (∀ x ∈ b', 0 < x) → (∀ x ∈ c', 0 < x) →
              b'.sum = d → c'.sum = d → (b' + c').gcd = 1 → b'.card + c'.card - 1 ≤ d →
              HasMultiTree d b' c' := by
            intro b' c' hb'2 hc'2 hn' hb'pos hc'pos hb'sum hc'sum hgcd' hle'
            rcases Multiset.card_eq_two.mp hb'2 with ⟨u1, u2, rfl⟩
            have hord : ∃ b1 b2 : ℕ, ({u1, u2} : Multiset ℕ) = {b1, b2} ∧ b1 ≤ b2 := by
              by_cases h12 : u1 ≤ u2
              · exact ⟨u1, u2, rfl, h12⟩
              · exact ⟨u2, u1, Multiset.pair_comm u1 u2, by omega⟩
            rcases hord with ⟨b1, b2, hpair, hb12⟩
            rw [hpair] at hb'pos hb'sum hgcd' hle' hn' ⊢
            have hn'' : 2 + c'.card = n := by simpa using hn'
            have hle'' : 2 + c'.card - 1 ≤ d := by simpa using hle'
            have hc'_ne : c' ≠ 0 := Multiset.card_pos.mp (by omega)
            rcases multiset_max_exists hc'_ne with ⟨cmax, hcmax_in, hcmax_ge⟩
            have hb1_pos : 0 < b1 := hb'pos b1 (by simp)
            have hb2_pos : 0 < b2 := hb'pos b2 (by simp)
            have hb12_sum : b1 + b2 = d := by simpa using hb'sum
            by_cases hlt_max : b1 < cmax
            · set c_er := c'.erase cmax
              set c2 := (cmax - b1) ::ₘ c_er
              have hc2_sum : c2.sum = d - b1 := by
                have := congrArg Multiset.sum (Multiset.cons_erase hcmax_in)
                rw [hc'sum, Multiset.sum_cons] at this; simp only [c2, c_er, Multiset.sum_cons]; omega
              have hc2_pos : ∀ z ∈ c2, 0 < z := fun z hz => by
                rcases Multiset.mem_cons.mp hz with rfl | h'
                · omega
                · exact hc'pos z (Multiset.mem_of_mem_erase h')
              have hc2_card : c2.card = c'.card := by
                simp only [c2, Multiset.card_cons, c_er, Multiset.card_erase_of_mem hcmax_in, Nat.pred_eq_sub_one]; omega
              have hgd2 : ({b2} + c2).gcd * (({b2} : Multiset ℕ).card + c2.card - 1) ≤ d - b1 := by
                have h1 : c2.card * ({b2} + c2).gcd ≤ c2.sum :=
                  multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hc2_pos z hz)
                    (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))))
                simp only [Multiset.card_singleton]; rw [hc2_sum] at h1
                have : 1 + c2.card - 1 = c2.card := by omega
                rw [this, mul_comm]; exact h1
              have hsub := ih (n - 1) (by omega) (d := d - b1) (b := {b2}) (c := c2)
                (by simp [hc2_card]; omega) (by simp) (by simp [c2])
                (fun z hz => by simp at hz; omega) hc2_pos (by simp; omega) hc2_sum hgd2
              have hle_att : ({b2} : Multiset ℕ).card + c_er.card ≤ d - b1 := by
                have h1 := multiset_sum_ge_mul_card (m := 1) (s := c2) (fun z hz => hc2_pos z hz)
                simp only [mul_one, hc2_sum, c2, Multiset.card_cons] at h1
                simp only [Multiset.card_singleton]; omega
              have hatt := multiTree_attach_white (d := d - b1) (m := b1) (y0 := cmax) (b := {b2}) (c := c_er)
                hb1_pos hlt_max hle_att hsub
              have hres := multiTree_cast (d' := d) (by omega) hatt
              have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
              rw [hbe, Multiset.cons_erase hcmax_in] at hres; exact hres
            · -- cmax <= b1 <= b2!
              rcases multiset_min_exists hc'_ne with ⟨x, hx_in, hx_le⟩
              set c_er := c'.erase x
              have hcer_ne : c_er ≠ 0 := by
                intro h0; have := congrArg Multiset.card h0; rw [Multiset.card_erase_of_mem hx_in] at this; simp at this; omega
              have hcer_pos : ∀ z ∈ c_er, 0 < z := fun z hz => hc'pos z (Multiset.mem_of_mem_erase hz)
              have hcer_sum : c_er.sum = d - x := by
                have := congrArg Multiset.sum (Multiset.cons_erase hx_in)
                rw [hc'sum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
              have hcer_card : c_er.card = c'.card - 1 := Multiset.card_erase_of_mem hx_in
              have hx_lt_b2 : x < b2 := by
                by_contra hge
                have hxe : x = b2 := by have := hx_le cmax hcmax_in; omega
                have hb1e : b1 = b2 := by have := hx_le cmax hcmax_in; omega
                have hcall : ∀ z ∈ c', z = b2 := fun z hz => by
                  have := hx_le z hz; have := hcmax_ge z hz; omega
                have hcs : c'.sum = c'.card * b2 := by
                  have h1 : c' = Multiset.replicate c'.card b2 := Multiset.eq_replicate.mpr ⟨rfl, hcall⟩
                  conv_lhs => rw [h1]; simp [smul_eq_mul]
                have hgcd_all : b2 ∣ ({b1, b2} + c').gcd := Multiset.dvd_gcd.mpr (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl
                    · rw [hb1e]
                    · exact dvd_refl _
                  · rw [hcall z h])
                rw [hgcd'] at hgcd_all
                have hb2_1 : b2 = 1 := by have := Nat.le_of_dvd (by decide) hgcd_all; omega
                rw [hb2_1] at hb1e hcs hb12_sum hle'; simp at hle' hcs hb12_sum; omega
              have hx_le_gap : x ≤ d + 2 - (2 + c'.card) :=
                multiset_min_le_gap (b := {b1, b2}) (c := c') (by simp) hc'2 (by simp; omega) hc'sum
                  (by simp at hle' ⊢; omega) (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> have := hx_le cmax hcmax_in <;> omega) hx_le
              have htry_b2 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x → HasMultiTree d {b1, b2} c' := by
                intro hgd1
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b1, b2 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum (by simpa using hgd1)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b1, b2 - x} : Multiset ℕ) = (b2 - x) ::ₘ {b1} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b2) (b := c_er) (c := {b1})
                  (hc'pos x hx_in) hx_lt_b2 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b2 ::ₘ ({b1} : Multiset ℕ)) = {b1, b2} := Multiset.pair_comm _ _
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
              by_cases hgd1 : (({b1, b2 - x} : Multiset ℕ) + c_er).gcd * (2 + c_er.card - 1) ≤ d - x
              · exact htry_b2 hgd1
              · -- Must have 3 <= c'.card and every z in c_er equals g1, hence x < g1 <= b1 and peeling from b1 works!
                set g1 := (({b1, b2 - x} : Multiset ℕ) + c_er).gcd
                have hgd1_gt : d - x < g1 * (2 + c_er.card - 1) := Nat.lt_of_not_le hgd1
                have hg1_pos : 0 < g1 := multiset_gcd_pos (by simp) (fun z hz => by
                  rcases Multiset.mem_add.mp hz with h | h
                  · simp at h; rcases h with rfl | rfl <;> omega
                  · exact hcer_pos z h)
                have hg1_dvd_cer : ∀ z ∈ c_er, g1 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                have hg1_ge : c_er.card * g1 ≤ d - x := by
                  rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz))
                have hg1_dvd_sum : g1 ∣ d - x := by
                  have h1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have h2 : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : d - x = b1 + (b2 - x) := by omega
                  rw [this]; exact Nat.dvd_add h1 h2
                have hcer_eq_g1 : d - x = c_er.card * g1 := by
                  rcases hg1_dvd_sum with ⟨q, hq⟩
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg1_ge) hg1_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g1 * q < g1 * (2 + c_er.card - 1) := by rw [← hq]; exact hgd1_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hqe : q = c_er.card := by omega
                  rw [hq, hqe, mul_comm]
                have hall_g1 : ∀ z ∈ c_er, z = g1 := by
                  intro z hz
                  have hz_ge : g1 ≤ z := Nat.le_of_dvd (hcer_pos z hz) (hg1_dvd_cer z hz)
                  by_contra hne
                  have hz_gt : g1 + 1 ≤ z := by omega
                  have hrest := multiset_sum_ge_mul_card (s := c_er.erase z) (m := g1)
                    (fun w hw => Nat.le_of_dvd (hcer_pos w (Multiset.mem_of_mem_erase hw))
                      (hg1_dvd_cer w (Multiset.mem_of_mem_erase hw)))
                  have hs := congrArg Multiset.sum (Multiset.cons_erase hz)
                  have hc' := Multiset.card_erase_of_mem hz
                  rw [hc', Nat.pred_eq_sub_one] at hrest
                  rw [hcer_sum, hcer_eq_g1, Multiset.sum_cons] at hs
                  have : c_er.card * g1 = (c_er.card - 1) * g1 + g1 := by
                    have h1 : 1 ≤ c_er.card := Multiset.card_pos.mpr hcer_ne
                    conv_lhs => rw [(by omega : c_er.card = (c_er.card - 1) + 1)]
                    rw [Nat.add_mul, one_mul]
                  omega
                have hg1_ndvd_x : ¬ g1 ∣ x := by
                  intro hdx
                  have hdb1 : g1 ∣ b1 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2 : g1 ∣ b2 := by
                    have : b2 = (b2 - x) + x := by omega
                    rw [this]; exact Nat.dvd_add hdb2x hdx
                  have hall : ∀ z ∈ ({b1, b2} : Multiset ℕ) + c', g1 ∣ z := by
                    intro z hz
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl
                      · exact hdb1
                      · exact hdb2
                    · by_cases hzx : z = x
                      · rwa [hzx]
                      · exact hg1_dvd_cer z ((Multiset.mem_erase_of_ne hzx).mpr h)
                  have h1 := Multiset.dvd_gcd.mpr hall; rw [hgcd'] at h1
                  have hg1_1 : g1 = 1 := by have := Nat.le_of_dvd (by decide) h1; omega
                  rw [hg1_1, one_mul] at hgd1_gt; omega
                have hx_lt_b1 : x < b1 := by
                  rcases Multiset.exists_mem_of_ne_zero hcer_ne with ⟨z0, hz0⟩
                  have hz0_eq : z0 = g1 := hall_g1 z0 hz0
                  have hz0_in : z0 ∈ c' := Multiset.mem_of_mem_erase hz0
                  have hle1 : x ≤ g1 := hz0_eq ▸ hx_le z0 hz0_in
                  have hne1 : x ≠ g1 := fun h => hg1_ndvd_x (h ▸ dvd_refl g1)
                  have hle2 : g1 ≤ b1 := le_trans (hz0_eq ▸ hcmax_ge z0 hz0_in) (le_of_not_gt hlt_max)
                  omega
                set g2 := (({b2, b1 - x} : Multiset ℕ) + c_er).gcd
                have hgd2 : g2 * (2 + c_er.card - 1) ≤ d - x := by
                  by_contra h2
                  have h2_gt : d - x < g2 * (2 + c_er.card - 1) := Nat.lt_of_not_le h2
                  have hg2_dvd_cer : ∀ z ∈ c_er, g2 ∣ z := fun z hz => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hz))
                  have hg2_ge : c_er.card * g2 ≤ d - x := by
                    rw [← hcer_sum]; exact multiset_sum_ge_mul_card (fun z hz => Nat.le_of_dvd (hcer_pos z hz) (hg2_dvd_cer z hz))
                  have hg2_dvd_sum : g2 ∣ d - x := by
                    have h1 : g2 ∣ b2 := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have h2' : g2 ∣ b1 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                    have : d - x = b2 + (b1 - x) := by omega
                    rw [this]; exact Nat.dvd_add h1 h2'
                  rcases hg2_dvd_sum with ⟨q, hq⟩
                  have hg2_pos : 0 < g2 := multiset_gcd_pos (by simp) (fun z hz => by
                    rcases Multiset.mem_add.mp hz with h | h
                    · simp at h; rcases h with rfl | rfl <;> omega
                    · exact hcer_pos z h)
                  have hq1 : c_er.card ≤ q := Nat.le_of_mul_le_mul_left (by rw [mul_comm, ← hq]; exact hg2_ge) hg2_pos
                  have hq2 : q < c_er.card + 1 := by
                    have : g2 * q < g2 * (2 + c_er.card - 1) := by rw [← hq]; exact h2_gt
                    have := Nat.lt_of_mul_lt_mul_left this; omega
                  have hcer_eq_g2 : d - x = c_er.card * g2 := by rw [hq, (by omega : q = c_er.card), mul_comm]
                  have hg12 : g1 = g2 := Nat.eq_of_mul_eq_mul_left (Multiset.card_pos.mpr hcer_ne) (hcer_eq_g1.symm.trans hcer_eq_g2)
                  have hdb2 : g1 ∣ b2 := hg12 ▸ Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have hdb2x : g1 ∣ b2 - x := Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (by simp)))
                  have : x = b2 - (b2 - x) := by omega
                  exact hg1_ndvd_x (this ▸ Nat.dvd_sub hdb2 hdb2x)
                have hsub := ih (n - 1) (by omega) (d := d - x) (b := {b2, b1 - x}) (c := c_er)
                  (by simp [hcer_card]; omega) (by simp) hcer_ne
                  (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> omega) hcer_pos
                  (by simp; omega) hcer_sum
                  (by change g2 * (({b2, b1 - x} : Multiset ℕ).card + c_er.card - 1) ≤ d - x; simpa using hgd2)
                have hsub_s := multiTree_symm hsub
                have hpair_sw : ({b2, b1 - x} : Multiset ℕ) = (b1 - x) ::ₘ {b2} := Multiset.pair_comm _ _
                rw [hpair_sw] at hsub_s
                have hatt := multiTree_attach_white (d := d - x) (m := x) (y0 := b1) (b := c_er) (c := {b2})
                  (hc'pos x hx_in) hx_lt_b1 (by simp [hcer_card]; omega) hsub_s
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                have hbe : (b1 ::ₘ ({b2} : Multiset ℕ)) = {b1, b2} := rfl
                rw [hbe, Multiset.cons_erase hx_in] at hres; exact hres
          by_cases hb2' : b.card = 2
          · exact hcase_card2 hb2' hc2 hn hbpos hcpos hbsum hcsum hgcd hle
          · by_cases hc2' : c.card = 2
            · exact multiTree_symm (hcase_card2 hc2' hb2 (by omega) hcpos hbpos hcsum hbsum
                (by rwa [add_comm]) (by omega))
            · have hb3 : 3 ≤ b.card := by omega
              have hc3 : 3 ≤ c.card := by omega
              rcases multiset_min_exists hb0 with ⟨xb, hxb_in, hxb_le⟩
              rcases multiset_min_exists hc0 with ⟨xc, hxc_in, hxc_le⟩
              rcases multiset_max_exists hc0 with ⟨yc, hyc_in, hyc_ge⟩
              rcases multiset_max_exists hb0 with ⟨yb, hyb_in, hyb_ge⟩
              have hnot_all_eq : ¬ (yc ≤ xb ∧ yb ≤ xc) := by
                rintro ⟨h1, h2⟩
                have hall : ∀ z ∈ b + c, z = xb := by
                  intro z hz
                  rcases Multiset.mem_add.mp hz with h | h
                  · have := hxb_le z h; have := hyb_ge z h; have := hxc_le yc hyc_in; omega
                  · have := hxc_le z h; have := hyc_ge z h; have := hxb_le yb hyb_in; omega
                have hgd_xb : xb ∣ (b + c).gcd := Multiset.dvd_gcd.mpr (fun z hz => by rw [hall z hz])
                rw [hgcd] at hgd_xb
                have hxb1 : xb = 1 := by
                  have := hbpos xb hxb_in; have := Nat.le_of_dvd (by decide) hgd_xb; omega
                have hbs : b.sum = b.card := by
                  have h1' : b = Multiset.replicate b.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inl hz))⟩
                  conv_lhs => rw [h1']; simp
                have hcs : c.sum = c.card := by
                  have h1' : c = Multiset.replicate c.card 1 := Multiset.eq_replicate.mpr ⟨rfl, fun z hz => hxb1 ▸ hall z (Multiset.mem_add.mpr (Or.inr hz))⟩
                  conv_lhs => rw [h1']; simp
                omega
              by_cases hside : xb ≤ xc ∧ xb < yc
              · rcases universal_multiTree_step_ge3 hb3 hc3 hbpos hcpos hbsum hcsum hgcd hle
                    hxb_in hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz)) hyc_in hside.2 with
                  ⟨y, hy_in, hxb_lty, hgd_next⟩
                set b_er := b.erase xb
                set c_er := c.erase y
                have hber_sum : b_er.sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxb_in); rw [hbsum, Multiset.sum_cons] at this; dsimp only [b_er]; omega
                have hcer_sum : ((y - xb) ::ₘ c_er).sum = d - xb := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hcsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, c_er]; omega
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hxb_in
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxb_gap : xb ≤ d + 2 - (b.card + c.card) :=
                  multiset_min_le_gap hb2 hc2 hbsum hcsum hle hxb_le (fun z hz => le_trans hside.1 (hxc_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xb) (b := b_er) (c := (y - xb) ::ₘ c_er)
                  (by simp [hber_card, hcer_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hbpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hcpos z (Multiset.mem_of_mem_erase h'))
                  hber_sum hcer_sum (by simpa [hber_card, hcer_card, (by omega : b.card - 1 + (c.card - 1 + 1) - 1 = b.card + c.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xb) (m := xb) (y0 := y) (b := b_er) (c := c_er)
                  (hbpos xb hxb_in) hxb_lty (by omega) hsub
                have hxb_le_d : xb ≤ d := hbsum ▸ Multiset.le_sum_of_mem hxb_in
                have hres := multiTree_cast (d' := d) (by omega) hatt
                rw [Multiset.cons_erase hxb_in, Multiset.cons_erase hy_in] at hres; exact hres
              · have hside2 : xc ≤ xb ∧ xc < yb := by
                  have h1 : xb ≤ yb := hxb_le yb hyb_in
                  have h2 : xc ≤ yc := hxc_le yc hyc_in
                  by_cases hle' : xb ≤ xc
                  · have : yc ≤ xb := by omega
                    omega
                  · omega
                rcases universal_multiTree_step_ge3 hc3 hb3 hcpos hbpos hcsum hbsum (by rwa [add_comm]) (by omega)
                    hxc_in hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz)) hyb_in hside2.2 with
                  ⟨y, hy_in, hxc_lty, hgd_next⟩
                set c_er := c.erase xc
                set b_er := b.erase y
                have hcer_sum : c_er.sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hxc_in); rw [hcsum, Multiset.sum_cons] at this; dsimp only [c_er]; omega
                have hber_sum : ((y - xc) ::ₘ b_er).sum = d - xc := by
                  have := congrArg Multiset.sum (Multiset.cons_erase hy_in); rw [hbsum, Multiset.sum_cons] at this
                  simp only [Multiset.sum_cons, b_er]; omega
                have hcer_card : c_er.card = c.card - 1 := Multiset.card_erase_of_mem hxc_in
                have hber_card : b_er.card = b.card - 1 := Multiset.card_erase_of_mem hy_in
                have hxc_gap : xc ≤ d + 2 - (c.card + b.card) :=
                  multiset_min_le_gap hc2 hb2 hcsum hbsum (by omega) hxc_le (fun z hz => le_trans hside2.1 (hxb_le z hz))
                have hsub := ih (n - 1) (by omega) (d := d - xc) (b := c_er) (c := (y - xc) ::ₘ b_er)
                  (by simp [hcer_card, hber_card]; omega)
                  (Multiset.card_pos.mp (by omega)) (by simp)
                  (fun z hz => hcpos z (Multiset.mem_of_mem_erase hz))
                  (fun z hz => by rcases Multiset.mem_cons.mp hz with rfl | h'; omega; exact hbpos z (Multiset.mem_of_mem_erase h'))
                  hcer_sum hber_sum (by simpa [hcer_card, hber_card, (by omega : c.card - 1 + (b.card - 1 + 1) - 1 = c.card + b.card - 2)] using hgd_next)
                have hatt := multiTree_attach_white (d := d - xc) (m := xc) (y0 := y) (b := c_er) (c := b_er)
                  (hcpos xc hxc_in) hxc_lty (by omega) hsub
                have hxc_le_d : xc ≤ d := hcsum ▸ Multiset.le_sum_of_mem hxc_in
                have hres := multiTree_symm (multiTree_cast (d' := d) (by omega) hatt)
                rw [Multiset.cons_erase hxc_in, Multiset.cons_erase hy_in] at hres; exact hres
    intro d b c hn hb0 hc0 hbpos hcpos hbsum hcsum hgd
    have hbc_ne : b + c ≠ 0 := by
      intro h; have := congrArg Multiset.card h; simp at this
      exact hb0 this.1
    have hbc_pos : ∀ x ∈ b + c, 0 < x := fun x hx => by
      rcases Multiset.mem_add.mp hx with h | h; exact hbpos x h; exact hcpos x h
    have hg_pos : 0 < (b + c).gcd := multiset_gcd_pos hbc_ne hbc_pos
    have hd_pos : 1 ≤ d := by
      rcases Multiset.exists_mem_of_ne_zero hb0 with ⟨x, hx⟩
      have h1 : x ≤ b.sum := Multiset.le_sum_of_mem hx; have := hbpos x hx; omega
    set g := (b + c).gcd
    have hgb : ∀ x ∈ b, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl hx))
    have hgc : ∀ x ∈ c, g ∣ x := fun x hx => Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inr hx))
    have hdb := multiset_div_gcd hg_pos hgb
    have hdc := multiset_div_gcd hg_pos hgc
    have hdg : g ∣ d := by rw [← hbsum]; exact ⟨(b.map (· / g)).sum, by rw [← hdb.2, mul_comm]⟩
    set b' := b.map (· / g)
    set c' := c.map (· / g)
    set d' := d / g
    have hb'sum : b'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdb.2, hbsum, Nat.div_mul_cancel hdg]
    have hc'sum : c'.sum = d' := by
      apply Nat.eq_of_mul_eq_mul_right hg_pos; rw [hdc.2, hcsum, Nat.div_mul_cancel hdg]
    have hb'pos : ∀ y ∈ b', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hbpos x hx) (hgb x hx)) hg_pos
    have hc'pos : ∀ y ∈ c', 0 < y := fun y hy => by
      rcases Multiset.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Nat.div_pos (Nat.le_of_dvd (hcpos x hx) (hgc x hx)) hg_pos
    have hg'_eq1 : (b' + c').gcd = 1 := by
      apply Nat.eq_one_of_dvd_one
      have hdvd_all : ∀ x ∈ b + c, g * (b' + c').gcd ∣ x := by
        intro x hx
        have hgx : g ∣ x := Multiset.gcd_dvd hx
        have hx_in : x / g ∈ b' + c' := by
          rcases Multiset.mem_add.mp hx with h | h
          · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
          · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
        have h3 := Nat.mul_dvd_mul_left g (Multiset.gcd_dvd hx_in)
        rwa [Nat.mul_div_cancel' hgx] at h3
      have h5 : g * (b' + c').gcd ≤ g := Nat.le_of_dvd hg_pos (Multiset.dvd_gcd.mpr hdvd_all)
      have hpos' : 0 < (b' + c').gcd := multiset_gcd_pos (by simp [b', c', hb0]) (fun y hy => by
        rcases Multiset.mem_add.mp hy with h | h; exact hb'pos y h; exact hc'pos y h)
      have hle1 : (b' + c').gcd ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using h5 : g * (b' + c').gcd ≤ g * 1) hg_pos
      have heq1 : (b' + c').gcd = 1 := by omega
      rw [heq1]
    have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hdg) hg_pos
    have hle' : b'.card + c'.card - 1 ≤ d' := by
      rw [Multiset.card_map, Multiset.card_map]
      have : g * (b.card + c.card - 1) ≤ g * d' := by rwa [Nat.mul_div_cancel' hdg]
      exact Nat.le_of_mul_le_mul_left this hg_pos
    have ht' := h_gcd1 (d := d') (b := b') (c := c') (by simp [b', c', hn]) (by simp [b', hb0]) (by simp [c', hc0])
      hb'pos hc'pos hb'sum hc'sum hg'_eq1 hle'
    have hinf := multiTree_inflate hd'_pos hg_pos ht'
    rw [hdb.1, hdc.1] at hinf
    exact multiTree_cast (Nat.div_mul_cancel hdg) hinf

private def permSum {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) : Perm (Fin (d₁ + d₂)) :=
  finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)

private lemma permSum_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (i : Fin d₁) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (p₁ i)) := by
  simp [permSum]

private lemma permSum_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (j : Fin d₂) :
    permSum p₁ p₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (p₂ j)) := by
  simp [permSum]

private lemma permSum_one {d₁ d₂ : ℕ} :
    permSum (1 : Perm (Fin d₁)) (1 : Perm (Fin d₂)) = 1 := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_mul {d₁ d₂ : ℕ} (p₁ q₁ : Perm (Fin d₁)) (p₂ q₂ : Perm (Fin d₂)) :
    permSum (p₁ * q₁) (p₂ * q₂) = permSum p₁ p₂ * permSum q₁ q₂ := by
  apply Equiv.ext; intro x
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
  cases s <;> simp [permSum]

private lemma permSum_inv {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    (permSum p₁ p₂)⁻¹ = permSum p₁⁻¹ p₂⁻¹ :=
  (eq_inv_of_mul_eq_one_right (by rw [← permSum_mul, mul_inv_cancel, mul_inv_cancel, permSum_one])).symm

private lemma permSum_zpow_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (i : Fin d₁) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl ((p₁ ^ k) i)) := by
  induction k using Int.induction_on generalizing i with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inl, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inl, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_zpow_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (k : ℤ) (j : Fin d₂) :
    (permSum p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr ((p₂ ^ k) j)) := by
  induction k using Int.induction_on generalizing j with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, Perm.mul_apply, permSum_inr, ih, zpow_add, zpow_one, Perm.mul_apply]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = -(n : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, Perm.mul_apply,
      permSum_inv, permSum_inr, ih, zpow_add, zpow_neg_one, Perm.mul_apply]

private lemma permSum_sameCycle_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₁) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔
      p₁.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inl] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inl.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inl p₁ p₂ k a⟩

private lemma permSum_sameCycle_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a b : Fin d₂) :
    (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b)) ↔
      p₂.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [permSum_zpow_inr] at hk
    have := finSumFinEquiv.injective hk
    exact ⟨k, Sum.inr.inj this⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, permSum_zpow_inr p₁ p₂ k a⟩

private lemma permSum_not_sameCycle_lr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂))
    (a : Fin d₁) (b : Fin d₂) :
    ¬ (permSum p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)) := by
  rintro ⟨k, hk⟩
  rw [permSum_zpow_inl] at hk
  have := finSumFinEquiv.injective hk
  exact Sum.inl_ne_inr this

private lemma permSum_oL_inl {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (a : Fin d₁) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) = oL p₁ a := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
      (orbSet p₁ a).image (fun i => finSumFinEquiv (Sum.inl i)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inl]
      constructor
      · intro hi; exact ⟨i, hi, rfl⟩
      · rintro ⟨j, hj, hjeq⟩
        have := Sum.inl.inj (finSumFinEquiv.injective hjeq)
        exact this ▸ hj
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc (permSum_not_sameCycle_lr p₁ p₂ a j)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inl.inj (finSumFinEquiv.injective hij)

private lemma permSum_oL_inr {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) (b : Fin d₂) :
    oL (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) = oL p₂ b := by
  classical
  have h : orbSet (permSum p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
      (orbSet p₂ b).image (fun j => finSumFinEquiv (Sum.inr j)) := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [mem_orbSet, Finset.mem_image]
      constructor
      · intro hsc; exact absurd hsc.symm (permSum_not_sameCycle_lr p₁ p₂ i b)
      · rintro ⟨_, _, heq⟩; exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
    | inr j =>
      simp only [mem_orbSet, Finset.mem_image, permSum_sameCycle_inr]
      constructor
      · intro hj; exact ⟨j, hj, rfl⟩
      · rintro ⟨k, hk, hkeq⟩
        have := Sum.inr.inj (finSumFinEquiv.injective hkeq)
        exact this ▸ hk
  rw [oL, oL, h, Finset.card_image_of_injective]
  intro i j hij
  exact Sum.inr.inj (finSumFinEquiv.injective hij)

private lemma permSum_fullCycleType {d₁ d₂ : ℕ} (p₁ : Perm (Fin d₁)) (p₂ : Perm (Fin d₂)) :
    fullCycleType (permSum p₁ p₂) = fullCycleType p₁ + fullCycleType p₂ := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm
    have h0 : ∀ {d : ℕ} (p : Perm (Fin d)), (fullCycleType p).count 0 = 0 := fun p =>
      Multiset.count_eq_zero.mpr (fun hmem => by
        simp only [fullCycleType, Multiset.mem_add, Multiset.mem_replicate] at hmem
        rcases hmem with hct | ⟨_, h1⟩
        · have := two_le_of_mem_cycleType hct; omega
        · omega)
    rw [Multiset.count_add, h0, h0, h0]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    apply Nat.eq_of_mul_eq_mul_left hm_pos
    rw [Multiset.count_add, mul_add, mul_count_fullCycleType, mul_count_fullCycleType, mul_count_fullCycleType]
    have hpart : (Finset.univ.filter (fun x : Fin (d₁ + d₂) => oL (permSum p₁ p₂) x = m)) =
        (Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)) ∪
        (Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j)) := by
      ext x
      obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
      cases s with
      | inl i =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inl]
        constructor
        · intro hi; left; exact ⟨i, hi, rfl⟩
        · rintro (⟨k, hk, hkeq⟩ | ⟨k, _, hkeq⟩)
          · have := Sum.inl.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
      | inr j =>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_image, permSum_oL_inr]
        constructor
        · intro hj; right; exact ⟨j, hj, rfl⟩
        · rintro (⟨k, _, hkeq⟩ | ⟨k, hk, hkeq⟩)
          · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
          · have := Sum.inr.inj (finSumFinEquiv.injective hkeq); exact this ▸ hk
    have hdisj : Disjoint
        ((Finset.univ.filter (fun i : Fin d₁ => oL p₁ i = m)).image (fun i => finSumFinEquiv (Sum.inl i)))
        ((Finset.univ.filter (fun j : Fin d₂ => oL p₂ j = m)).image (fun j => finSumFinEquiv (Sum.inr j))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
      exact Sum.inr_ne_inl (finSumFinEquiv.injective heq)
    rw [hpart, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Sum.inl.inj (finSumFinEquiv.injective h)),
      Finset.card_image_of_injective _ (fun a b h => Sum.inr.inj (finSumFinEquiv.injective h))]

private lemma permSum_glue_alg {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂ = 1 := by
  intro i₁ i₂ j₁ j₂
  have hcomm : swap j₁ j₂ * permSum y₁ y₂ = permSum y₁ y₂ * swap i₁ i₂ := by
    apply Equiv.ext; intro x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl a =>
      simp only [Perm.mul_apply, permSum_inl]
      by_cases ha : a = u₁
      · subst ha
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inl a)) = i₂ := swap_apply_left i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a))) = j₂ := swap_apply_left j₁ j₂
        rw [h1, h2]; exact (permSum_inr y₁ y₂ u₂).symm
      · have hne1 : finSumFinEquiv (Sum.inl a) ≠ i₁ := fun h => ha (Sum.inl.inj (finSumFinEquiv.injective h))
        have hne2 : finSumFinEquiv (Sum.inl a) ≠ i₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        have hne3 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₁ := fun h =>
          ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
        have hne4 : finSumFinEquiv (Sum.inl (y₁ a)) ≠ j₂ := fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inl]
    | inr b =>
      simp only [Perm.mul_apply, permSum_inr]
      by_cases hb : b = u₂
      · subst hb
        have h1 : swap i₁ i₂ (finSumFinEquiv (Sum.inr b)) = i₁ := swap_apply_right i₁ i₂
        have h2 : swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b))) = j₁ := swap_apply_right j₁ j₂
        rw [h1, h2]; exact (permSum_inl y₁ y₂ u₁).symm
      · have hne1 : finSumFinEquiv (Sum.inr b) ≠ i₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne2 : finSumFinEquiv (Sum.inr b) ≠ i₂ := fun h => hb (Sum.inr.inj (finSumFinEquiv.injective h))
        have hne3 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₁ := fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)
        have hne4 : finSumFinEquiv (Sum.inr (y₂ b)) ≠ j₂ := fun h =>
          hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
        rw [swap_apply_of_ne_of_ne hne1 hne2, swap_apply_of_ne_of_ne hne3 hne4, permSum_inr]
  calc (permSum x₁ x₂ * swap j₁ j₂) * (permSum y₁ y₂ * swap i₁ i₂) * permSum z₁ z₂
      = permSum x₁ x₂ * (swap j₁ j₂ * permSum y₁ y₂) * swap i₁ i₂ * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * (permSum y₁ y₂ * swap i₁ i₂) * swap i₁ i₂ * permSum z₁ z₂ := by rw [hcomm]
    _ = permSum x₁ x₂ * permSum y₁ y₂ * (swap i₁ i₂ * swap i₁ i₂) * permSum z₁ z₂ := by group
    _ = permSum x₁ x₂ * permSum y₁ y₂ * permSum z₁ z₂ := by rw [swap_mul_self, mul_one]
    _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by rw [permSum_mul, permSum_mul]
    _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]

private lemma permSum_glue_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let i₁ := finSumFinEquiv (Sum.inl u₁)
    let i₂ := finSumFinEquiv (Sum.inr u₂)
    let j₁ := finSumFinEquiv (Sum.inl (y₁ u₁))
    let j₂ := finSumFinEquiv (Sum.inr (y₂ u₂))
    Transitive (permSum x₁ x₂ * swap j₁ j₂) (permSum y₁ y₂ * swap i₁ i₂) (permSum z₁ z₂) := by
  intro i₁ i₂ j₁ j₂
  have hxyz' := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  rw [transitive_iff_yz hxyz']
  set y' := permSum y₁ y₂ * swap i₁ i₂
  set z' := permSum z₁ z₂
  set G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d₁ + d₂))))
  have hy'_mem : y' ∈ G := Subgroup.subset_closure (by simp)
  have hz'_mem : z' ∈ G := Subgroup.subset_closure (by simp)
  have hnot : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hstep_y : ∀ a b : Fin (d₁ + d₂), (permSum y₁ y₂).SameCycle a b → ∃ g ∈ G, g a = b := by
    intro a b hab
    have hsc : y'.SameCycle a b := by
      by_cases ha1 : (permSum y₁ y₂).SameCycle i₁ a
      · have hb1 : (permSum y₁ y₂).SameCycle i₁ b := ha1.trans hab
        have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inl ha1)
        have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inl hb1)
        exact h1.symm.trans h2
      · by_cases ha2 : (permSum y₁ y₂).SameCycle i₂ a
        · have hb2 : (permSum y₁ y₂).SameCycle i₂ b := ha2.trans hab
          have h1 := (sameCycle_mul_swap (permSum y₁ y₂) hnot a).mpr (Or.inr ha2)
          have h2 := (sameCycle_mul_swap (permSum y₁ y₂) hnot b).mpr (Or.inr hb2)
          exact h1.symm.trans h2
        · exact (sameCycle_mul_swap_other (permSum y₁ y₂) ha1 ha2).mpr hab
    rcases hsc with ⟨k, hk⟩
    exact ⟨y' ^ k, Subgroup.zpow_mem G hy'_mem k, hk⟩
  have hreach_inl : ∀ a b : Fin d₁,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inl b) := by
    intro a b
    have h1 := (transitive_iff_yz hxyz₁).mp htr₁ a b
    rcases h1 with ⟨g₁, hg₁, rfl⟩
    induction hg₁ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inl y₁ y₂ a (y₁ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inl z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hreach_inr : ∀ a b : Fin d₂,
      ∃ g ∈ G, g (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr b) := by
    intro a b
    have h2 := (transitive_iff_yz hxyz₂).mp htr₂ a b
    rcases h2 with ⟨g₂, hg₂, rfl⟩
    induction hg₂ using Subgroup.closure_induction generalizing a with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hxy | hxz
      · rw [hxy]; exact hstep_y _ _ ((permSum_sameCycle_inr y₁ y₂ a (y₂ a)).mpr ⟨1, by simp⟩)
      · rw [hxz]; exact ⟨z', hz'_mem, permSum_inr z₁ z₂ a⟩
    | one => exact ⟨1, Subgroup.one_mem G, rfl⟩
    | mul x₁ x₂ _ _ ih1 ih2 =>
      rcases ih2 a with ⟨g2, hg2, heq2⟩
      rcases ih1 (x₂ a) with ⟨g1, hg1, heq1⟩
      exact ⟨g1 * g2, Subgroup.mul_mem G hg1 hg2, by rw [Perm.mul_apply, heq2, heq1]; rfl⟩
    | inv x _ ih =>
      rcases ih (x⁻¹ a) with ⟨g, hg, heq⟩
      rw [perm_apply_inv] at heq
      exact ⟨g⁻¹, Subgroup.inv_mem G hg, (Perm.inv_eq_iff_eq).mpr heq.symm⟩
  have hbridge : ∃ g ∈ G, g i₁ = finSumFinEquiv (Sum.inr (y₂ u₂)) := by
    refine ⟨y', hy'_mem, ?_⟩
    change permSum y₁ y₂ (swap i₁ i₂ i₁) = finSumFinEquiv (Sum.inr (y₂ u₂))
    rw [swap_apply_left, permSum_inr]
  intro p q
  obtain ⟨sp, rfl⟩ := finSumFinEquiv.surjective p
  obtain ⟨sq, rfl⟩ := finSumFinEquiv.surjective q
  cases sp with
  | inl a =>
    cases sq with
    | inl b => exact hreach_inl a b
    | inr b =>
      rcases hreach_inl a u₁ with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inr (y₂ u₂) b with ⟨g2, hg2, heq2⟩
      exact ⟨g2 * gb * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 hgb) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, show finSumFinEquiv (Sum.inl u₁) = i₁ from rfl,
          heqb, heq2]⟩
  | inr a =>
    cases sq with
    | inr b => exact hreach_inr a b
    | inl b =>
      rcases hreach_inr a (y₂ u₂) with ⟨g1, hg1, heq1⟩
      rcases hbridge with ⟨gb, hgb, heqb⟩
      rcases hreach_inl u₁ b with ⟨g2, hg2, heq2⟩
      have hbinv : gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂))) = i₁ :=
        (Perm.inv_eq_iff_eq).mpr heqb.symm
      exact ⟨g2 * gb⁻¹ * g1, Subgroup.mul_mem G (Subgroup.mul_mem G hg2 (Subgroup.inv_mem G hgb)) hg1, by
        rw [Perm.mul_apply, Perm.mul_apply, heq1, hbinv,
          show i₁ = finSumFinEquiv (Sum.inl u₁) from rfl, heq2]⟩

private lemma ofFn_split_multiset {n m : ℕ} (hm : m ≤ n) (f : Fin n → ℕ) :
    (List.ofFn f : Multiset ℕ) =
    (List.ofFn (fun i : Fin m => f (Fin.castLE hm i)) : Multiset ℕ) +
    (List.ofFn (fun i : Fin (n - m) => f ⟨m + i.val, by omega⟩) : Multiset ℕ) := by
  rw [Multiset.coe_add]
  apply congrArg (fun l : List ℕ => (l : Multiset ℕ))
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with him
    · rfl
    · congr 1; exact Fin.ext (by dsimp; omega)

private lemma ofFn_snoc_multiset {n : ℕ} (f : Fin n → ℕ) (a : ℕ) :
    (List.ofFn (Fin.snoc f a) : Multiset ℕ) = (List.ofFn f : Multiset ℕ) + {a} := by
  have h : List.ofFn (Fin.snoc f a) = List.ofFn f ++ [a] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split_ifs with hin
      · simp [Fin.snoc, hin]
      · have hi_eq : i = n := by simp at hi1; omega
        subst hi_eq; simp [Fin.snoc]
  rw [h, ← Multiset.coe_add, Multiset.coe_singleton]

private lemma ofFn_update_add_one {n : ℕ} (f : Fin n → ℕ) (i₀ : Fin n) :
    (List.ofFn (Function.update f i₀ (f i₀ + 1)) : Multiset ℕ) + {f i₀} =
    (List.ofFn f : Multiset ℕ) + {f i₀ + 1} := by
  have h1 : ∀ (L : List ℕ) (idx : ℕ) (hidx : idx < L.length),
      (L.set idx (L[idx] + 1) : Multiset ℕ) + {L[idx]} = (L : Multiset ℕ) + {L[idx] + 1} := by
    intro L
    induction L with
    | nil => intro idx hidx; simp at hidx
    | cons a t ih =>
      intro idx hidx
      cases idx with
      | zero =>
        simp only [List.set_cons_zero, List.getElem_cons_zero, multiset_coe_cons_eq]
        rw [← Multiset.singleton_add, ← Multiset.singleton_add]; abel
      | succ k =>
        simp only [List.set_cons_succ, List.getElem_cons_succ, multiset_coe_cons_eq]
        have hk : k < t.length := by simp at hidx; omega
        have hrec := ih k hk
        calc a ::ₘ (t.set k (t[k] + 1) : Multiset ℕ) + {t[k]}
            = a ::ₘ ((t.set k (t[k] + 1) : Multiset ℕ) + {t[k]}) := by rw [Multiset.cons_add]
          _ = a ::ₘ ((t : Multiset ℕ) + {t[k] + 1}) := by rw [hrec]
          _ = a ::ₘ (t : Multiset ℕ) + {t[k] + 1} := by rw [Multiset.cons_add]
  have hset : List.ofFn (Function.update f i₀ (f i₀ + 1)) =
      (List.ofFn f).set i₀.val ((List.ofFn f)[i₀.val]'(by simp) + 1) := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_ofFn, List.getElem_set]
      split_ifs with h
      · have hj : (⟨j, by simp at hj1; omega⟩ : Fin n) = i₀ := Fin.ext h.symm
        rw [hj, Function.update_self]
      · exact Function.update_of_ne (fun heq => h (congrArg Fin.val heq).symm) _ _
  have h2 := h1 (List.ofFn f) i₀.val (by simp)
  rw [hset]
  simpa only [List.getElem_ofFn, Fin.eta] using h2

private lemma fin_update_sub_one_sum {n : ℕ} (f : Fin n → ℕ) (i₀ : Fin n) (h : 1 ≤ f i₀) :
    (∑ i, Function.update f i₀ (f i₀ - 1) i) + 1 = ∑ i, f i := by
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)
  have h2 := Finset.add_sum_erase Finset.univ (Function.update f i₀ (f i₀ - 1)) (Finset.mem_univ i₀)
  have hrest : ∑ x ∈ Finset.univ.erase i₀, Function.update f i₀ (f i₀ - 1) x =
      ∑ x ∈ Finset.univ.erase i₀, f x :=
    Finset.sum_congr rfl (fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _)
  rw [Function.update_self, hrest] at h2
  clear * - h h1 h2; omega

private lemma fin_exists_pos_of_sum_pos {n : ℕ} {f : Fin n → ℕ} (h : 1 ≤ ∑ i, f i) :
    ∃ i : Fin n, 1 ≤ f i := by
  by_contra hnone
  push Not at hnone
  have h0 : ∑ i, f i = 0 := Finset.sum_eq_zero (fun i _ => Nat.lt_one_iff.mp (hnone i))
  clear * - h h0; omega

private lemma split_excess_vec {k : ℕ} (tot : Fin k → ℕ) (s : ℕ) (hs : s ≤ ∑ i, tot i) :
    ∃ e1 e2 : Fin k → ℕ, (∀ i, e1 i + e2 i = tot i) ∧ ∑ i, e1 i = s := by
  induction k generalizing s with
  | zero =>
    have hs0 : s = 0 := by simp at hs; exact hs
    subst hs0
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩
  | succ n ih =>
    rw [Fin.sum_univ_castSucc] at hs
    let a := min s (tot (Fin.last n))
    have ha1 : a ≤ s := min_le_left _ _
    have ha2 : a ≤ tot (Fin.last n) := min_le_right _ _
    have hs' : s - a ≤ ∑ i : Fin n, tot i.castSucc := by
      have : a = s ∨ a = tot (Fin.last n) := min_choice s (tot (Fin.last n))
      clear * - hs ha1 ha2 this; omega
    rcases ih (fun i => tot i.castSucc) (s - a) hs' with ⟨e1', e2', hadd', hsum'⟩
    refine ⟨Fin.snoc e1' a, Fin.snoc e2' (tot (Fin.last n) - a), ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        clear * - ha2; omega
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact hadd' j
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hsum']
      clear * - ha1; omega

private lemma multiset_exists_ge_two_of_card_lt_sum {M : Multiset ℕ} (h : M.card < M.sum) :
    ∃ x ∈ M, 2 ≤ x := by
  by_contra hnone
  push Not at hnone
  have hle_gen : ∀ S : Multiset ℕ, (∀ x ∈ S, x < 2) → S.sum ≤ S.card := by
    intro S
    induction S using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hlt
      have ha : a ≤ 1 := Nat.lt_succ_iff.mp (hlt a (Multiset.mem_cons_self a s))
      have hs := ih (fun x hx => hlt x (Multiset.mem_cons_of_mem hx))
      simp only [Multiset.sum_cons, Multiset.card_cons]
      clear * - ha hs; omega
  have hle := hle_gen M hnone
  clear * - h hle; omega

private lemma list_ofFn_sum {n : ℕ} (f : Fin n → ℕ) :
    (List.ofFn f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ih]

/-- A genus-0 multi-tree realization `(x, y, z)` on `Fin d` possessing a dart `u`
    incident to a white cycle of length `w` and a black cycle of length `v`. -/
private def HasMultiTreeEdgeAt (d : ℕ) (b c : Multiset ℕ) (w v : ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (u : Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (b.card + c.card - 1) ::ₘ Multiset.replicate (d - (b.card + c.card - 1)) 1 ∧
    fullCycleType y = b ∧ fullCycleType z = c ∧
    oL y u = w ∧ oL z u = v

private lemma edgeAt_cast {d d' : ℕ} (h : d = d') {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d' b c w v := by
  subst h; exact ht

private lemma edgeAt_symm {d : ℕ} {b c : Multiset ℕ} {w v : ℕ}
    (ht : HasMultiTreeEdgeAt d b c w v) : HasMultiTreeEdgeAt d c b v w := by
  rcases ht with ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, hzu⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg | hg
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : x⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : y⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · rw [hg]; simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : z⁻¹ ∈ ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hgi⟩
    exact ⟨g, hsub hg, hgi⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, u, hxyz', htr', ?_, ?_, ?_, ?_, ?_⟩
  · rw [fullCycleType_inv, hfx, add_comm c.card b.card]
  · rw [fullCycleType_inv, hfz]
  · rw [fullCycleType_inv, hfy]
  · rw [oL_inv, hzu]
  · rw [oL_inv, hyu]

/-- Transitivity of 2-vertex edge gluing `(x₁ ⊕ x₂, (y₁ ⊕ y₂) τ, τ (z₁ ⊕ z₂))`. -/
private lemma glue_2edge_transitive {d₁ d₂ : ℕ}
    {x₁ y₁ z₁ : Perm (Fin d₁)} {x₂ y₂ z₂ : Perm (Fin d₂)}
    (hxyz₁ : x₁ * y₁ * z₁ = 1) (hxyz₂ : x₂ * y₂ * z₂ = 1)
    (htr₁ : Transitive x₁ y₁ z₁) (htr₂ : Transitive x₂ y₂ z₂)
    (u₁ : Fin d₁) (u₂ : Fin d₂) :
    let e₁ := finSumFinEquiv (Sum.inl u₁)
    let e₂ := finSumFinEquiv (Sum.inr u₂)
    let τ := swap e₁ e₂
    Transitive (permSum x₁ x₂) (permSum y₁ y₂ * τ) (τ * permSum z₁ z₂) := by
  intro e₁ e₂ τ
  let x' : Perm (Fin (d₁ + d₂)) := permSum x₁ x₂
  let y' : Perm (Fin (d₁ + d₂)) := permSum y₁ y₂ * τ
  let z' : Perm (Fin (d₁ + d₂)) := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  rw [transitive_iff_xy hxyz']
  let H := Subgroup.closure ({x', y'} : Set (Perm (Fin (d₁ + d₂))))
  have hx'H : x' ∈ H := Subgroup.subset_closure (Set.mem_insert x' _)
  have hy'H : y' ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'))
  have hdisj : ¬ (permSum y₁ y₂).SameCycle e₁ e₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hsc_e1_e2 : y'.SameCycle e₁ e₂ :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj e₂).mpr (Or.inr (SameCycle.refl _ e₂))
  have hsc_e1_y1u1 : y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
    (sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inl ⟨1, by rw [zpow_one]; exact permSum_inl y₁ y₂ u₁⟩)
  have hsc_e2_y2u2 : y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
    hsc_e1_e2.symm.trans ((sameCycle_mul_swap (permSum y₁ y₂) hdisj _).mpr
      (Or.inr ⟨1, by rw [zpow_one]; exact permSum_inr y₁ y₂ u₂⟩))
  rcases hsc_e1_y1u1 with ⟨k₁, hk₁⟩
  rcases hsc_e2_y2u2 with ⟨k₂, hk₂⟩
  rcases hsc_e1_e2 with ⟨km, hkm⟩
  -- Left half: P₁ i := ∃ g ∈ H, g e₁ = inl i
  let P₁ : Fin d₁ → Prop := fun i => ∃ g ∈ H, g e₁ = finSumFinEquiv (Sum.inl i)
  have hP1_u1 : P₁ u₁ := ⟨1, H.one_mem, rfl⟩
  have hP1_all : ∀ i : Fin d₁, P₁ i := by
    let K₁ : Subgroup (Perm (Fin d₁)) := {
      carrier := { g₁ | ∀ i, P₁ i ↔ P₁ (g₁ i) }
      mul_mem' := fun ha hb i => (hb i).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha i => by
        have := (ha (a⁻¹ i)).symm
        simpa using this
    }
    have hle₁ : Subgroup.closure ({x₁, y₁} : Set (Perm (Fin d₁))) ≤ K₁ := by
      rw [Subgroup.closure_le]
      intro g₁ hg₁
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₁
      rcases hg₁ with hg₁ | hg₁
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgi, permSum_inl]⟩
        · rintro ⟨g, hg, hgi⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgi]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i))) = _
          rw [permSum_inv, permSum_inl, perm_inv_apply]
      · rw [hg₁]; intro i
        constructor
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact ⟨y' ^ k₁, Subgroup.zpow_mem H hy'H k₁, hk₁⟩
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inl i))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
        · rintro ⟨g, hg, hgi⟩
          by_cases hi : i = u₁
          · subst hi; exact hP1_u1
          · have hne1 : finSumFinEquiv (Sum.inl i) ≠ e₁ := fun h =>
              hi (Sum.inl.inj (finSumFinEquiv.injective h))
            have hne2 : finSumFinEquiv (Sum.inl i) ≠ e₂ := fun h =>
              Sum.inl_ne_inr (finSumFinEquiv.injective h)
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgi]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inl, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro i
    rcases ((transitive_iff_xy hxyz₁).mp htr₁) u₁ i with ⟨g₁, hg₁, hgi⟩
    exact hgi ▸ (hle₁ hg₁ u₁).mp hP1_u1
  -- Right half: P₂ j := ∃ g ∈ H, g e₂ = inr j
  let P₂ : Fin d₂ → Prop := fun j => ∃ g ∈ H, g e₂ = finSumFinEquiv (Sum.inr j)
  have hP2_u2 : P₂ u₂ := ⟨1, H.one_mem, rfl⟩
  have hP2_all : ∀ j : Fin d₂, P₂ j := by
    let K₂ : Subgroup (Perm (Fin d₂)) := {
      carrier := { g₂ | ∀ j, P₂ j ↔ P₂ (g₂ j) }
      mul_mem' := fun ha hb j => (hb j).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha j => by
        have := (ha (a⁻¹ j)).symm
        simpa using this
    }
    have hle₂ : Subgroup.closure ({x₂, y₂} : Set (Perm (Fin d₂))) ≤ K₂ := by
      rw [Subgroup.closure_le]
      intro g₂ hg₂
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg₂
      rcases hg₂ with hg₂ | hg₂
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          exact ⟨x' * g, H.mul_mem hx'H hg, by rw [Perm.mul_apply, hgj, permSum_inr]⟩
        · rintro ⟨g, hg, hgj⟩
          refine ⟨x'⁻¹ * g, H.mul_mem (H.inv_mem hx'H) hg, ?_⟩
          rw [Perm.mul_apply, hgj]
          change (permSum x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j))) = _
          rw [permSum_inv, permSum_inr, perm_inv_apply]
      · rw [hg₂]; intro j
        constructor
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact ⟨y' ^ k₂, Subgroup.zpow_mem H hy'H k₂, hk₂⟩
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y' * g, H.mul_mem hy'H hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            change permSum y₁ y₂ (τ (finSumFinEquiv (Sum.inr j))) = _
            rw [swap_apply_of_ne_of_ne hne1 hne2, permSum_inr]
        · rintro ⟨g, hg, hgj⟩
          by_cases hj : j = u₂
          · subst hj; exact hP2_u2
          · have hne1 : finSumFinEquiv (Sum.inr j) ≠ e₁ := fun h =>
              Sum.inr_ne_inl (finSumFinEquiv.injective h)
            have hne2 : finSumFinEquiv (Sum.inr j) ≠ e₂ := fun h =>
              hj (Sum.inr.inj (finSumFinEquiv.injective h))
            refine ⟨y'⁻¹ * g, H.mul_mem (H.inv_mem hy'H) hg, ?_⟩
            rw [Perm.mul_apply, hgj]
            have hinv : y'⁻¹ = τ * permSum y₁⁻¹ y₂⁻¹ := by
              simp only [y', τ, mul_inv_rev, swap_inv, permSum_inv]
            rw [hinv, Perm.mul_apply, permSum_inr, perm_inv_apply,
              swap_apply_of_ne_of_ne hne1 hne2]
    intro j
    rcases ((transitive_iff_xy hxyz₂).mp htr₂) u₂ j with ⟨g₂, hg₂, hgj⟩
    exact hgj ▸ (hle₂ hg₂ u₂).mp hP2_u2
  -- Every vertex is reachable from e₁
  have hfrom_e1 : ∀ v : Fin (d₁ + d₂), ∃ g ∈ H, g e₁ = v := by
    intro v
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective v
    cases s with
    | inl i => exact hP1_all i
    | inr j =>
      rcases hP2_all j with ⟨g, hg, hgj⟩
      refine ⟨g * y' ^ km, H.mul_mem hg (Subgroup.zpow_mem H hy'H km), ?_⟩
      rw [Perm.mul_apply, hkm, hgj]
  intro a b
  rcases hfrom_e1 a with ⟨ga, hga, hgae⟩
  rcases hfrom_e1 b with ⟨gb, hgb, hgbe⟩
  refine ⟨gb * ga⁻¹, H.mul_mem hgb (H.inv_mem hga), ?_⟩
  rw [Perm.mul_apply, ← hgae, perm_inv_apply, hgbe]

/-- 2-vertex edge gluing of two multi-trees with marked edges `(w₁, v₁)` and `(w₂, v₂)`. -/
private lemma glue_2edge_multiTree {d₁ d₂ w₁ w₂ v₁ v₂ : ℕ}
    {b₁' b₂' c₁' c₂' : Multiset ℕ}
    (ht₁ : HasMultiTreeEdgeAt d₁ (w₁ ::ₘ b₁') (v₁ ::ₘ c₁') w₁ v₁)
    (ht₂ : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ b₂') (v₂ ::ₘ c₂') w₂ v₂) :
    ∃ x y z : Perm (Fin (d₁ + d₂)),
      fullCycleType x =
        ((b₁'.card + c₁'.card + 1) ::ₘ Multiset.replicate (d₁ - (b₁'.card + c₁'.card + 1)) 1) +
        ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) ∧
      fullCycleType y = (w₁ + w₂) ::ₘ (b₁' + b₂') ∧
      fullCycleType z = (v₁ + v₂) ::ₘ (c₁' + c₂') ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases ht₁ with ⟨x₁, y₁, z₁, u₁, hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hyu₁, hzu₁⟩
  rcases ht₂ with ⟨x₂, y₂, z₂, u₂, hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, hyu₂, hzu₂⟩
  let e₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁ : Fin d₁ ⊕ Fin d₂)
  let e₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂ : Fin d₁ ⊕ Fin d₂)
  let τ := swap e₁ e₂
  let x' := permSum x₁ x₂
  let y' := permSum y₁ y₂ * τ
  let z' := τ * permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := by
    calc x' * y' * z' = permSum x₁ x₂ * permSum y₁ y₂ * (τ * τ) * permSum z₁ z₂ := by
          simp only [x', y', z', mul_assoc]
      _ = permSum (x₁ * y₁ * z₁) (x₂ * y₂ * z₂) := by
          simp only [τ, swap_mul_self, mul_one, ← permSum_mul]
      _ = 1 := by rw [hxyz₁, hxyz₂, permSum_one]
  have htr' : Transitive x' y' z' :=
    glue_2edge_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hfx' : fullCycleType x' =
      ((b₁'.card + c₁'.card + 1) ::ₘ Multiset.replicate (d₁ - (b₁'.card + c₁'.card + 1)) 1) +
      ((b₂'.card + c₂'.card + 1) ::ₘ Multiset.replicate (d₂ - (b₂'.card + c₂'.card + 1)) 1) := by
    rw [permSum_fullCycleType, hfx₁, hfx₂]
    have h1 : (w₁ ::ₘ b₁').card + (v₁ ::ₘ c₁').card - 1 = b₁'.card + c₁'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    have h2 : (w₂ ::ₘ b₂').card + (v₂ ::ₘ c₂').card - 1 = b₂'.card + c₂'.card + 1 := by
      simp only [Multiset.card_cons]; omega
    rw [h1, h2]
  have hfy' : fullCycleType y' = (w₁ + w₂) ::ₘ (b₁' + b₂') := by
    have hmerge := fullCycleType_mul_swap (permSum y₁ y₂) (permSum_not_sameCycle_lr y₁ y₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂, permSum_fullCycleType, hfy₁, hfy₂] at hmerge
    have hcancel : fullCycleType y' + (w₁ ::ₘ {w₂}) =
        ((w₁ + w₂) ::ₘ (b₁' + b₂')) + (w₁ ::ₘ {w₂}) := by
      calc fullCycleType y' + (w₁ ::ₘ {w₂})
          = (w₁ ::ₘ b₁') + (w₂ ::ₘ b₂') + {w₁ + w₂} := hmerge
        _ = ((w₁ + w₂) ::ₘ (b₁' + b₂')) + (w₁ ::ₘ {w₂}) := by
            rw [Multiset.cons_add, Multiset.add_cons, multiset_add_singleton,
              Multiset.cons_add, Multiset.add_cons, multiset_add_singleton]
    exact add_right_cancel hcancel
  have hfz' : fullCycleType z' = (v₁ + v₂) ::ₘ (c₁' + c₂') := by
    have hmerge := fullCycleType_swap_mul (permSum z₁ z₂) (permSum_not_sameCycle_lr z₁ z₂ u₁ u₂)
    rw [permSum_oL_inl, permSum_oL_inr, hzu₁, hzu₂, permSum_fullCycleType, hfz₁, hfz₂] at hmerge
    have hcancel : fullCycleType z' + (v₁ ::ₘ {v₂}) =
        ((v₁ + v₂) ::ₘ (c₁' + c₂')) + (v₁ ::ₘ {v₂}) := by
      calc fullCycleType z' + (v₁ ::ₘ {v₂})
          = (v₁ ::ₘ c₁') + (v₂ ::ₘ c₂') + {v₁ + v₂} := hmerge
        _ = ((v₁ + v₂) ::ₘ (c₁' + c₂')) + (v₁ ::ₘ {v₂}) := by
            rw [Multiset.cons_add, Multiset.add_cons, multiset_add_singleton,
              Multiset.cons_add, Multiset.add_cons, multiset_add_singleton]
    exact add_right_cancel hcancel
  exact ⟨x', y', z', hfx', hfy', hfz', hxyz', htr'⟩

/-- Case 1 of `universal_multiTree_edgeAt`: `w = 1` and `2 ≤ v`. -/
private lemma edgeAt_of_w_eq_one {d v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hv2 : 2 ≤ v) (hf3 : 3 ≤ b_rem.card + c_rem.card + 1)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 1 + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem) :
    HasMultiTreeEdgeAt d (1 ::ₘ b_rem) (v ::ₘ c_rem) 1 v := by
  have hbr_ne : b_rem ≠ 0 := by
    intro h0; subst h0; simp at hbsum; omega
  have hd_pos : 1 ≤ d := by omega
  have hgcd : (b_rem + ((v - 1) ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl h1b)
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_sub : b_rem.card + ((v - 1) ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 1) b_rem ((v - 1) ::ₘ c_rem) := by
    apply universal_multiTree (b_rem.card + ((v - 1) ::ₘ c_rem).card) rfl hbr_ne
      (by simp) hbr_pos
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · omega
    · simp only [Multiset.sum_cons]; omega
    · rw [hgcd, one_mul, hcard_sub]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, _, hzf₀⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz₀ ▸ Multiset.mem_cons_self (v - 1) c_rem) with ⟨u₀, hu₀⟩
  rcases hzf₀ u₀ with ⟨u₁, hzu₁, hxu₁⟩
  have hoL_z : oL z₀ u₁ = v - 1 := by rw [← oL_of_sameCycle hzu₁, hu₀]
  have hoL_x : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard_sub]
  have hlift := lift_opB hxyz₀ htr₀ u₁
  rcases hlift with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy0, hz0, _, _, _, _⟩
  have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    rw [hoL_x, hfx₀, hcard_sub] at hfx₁
    have hrep : d - 1 - (b_rem.card + c_rem.card) = d - (b_rem.card + c_rem.card + 1) := by omega
    rw [hrep] at hfx₁
    have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType (ext0 x₀ * swap (y₀ u₁).succ 0) + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₁
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} :=
          multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy_eq : fullCycleType (ext0 y₀) = 1 ::ₘ b_rem := by
    rw [hfy₁, hfy₀, multiset_add_singleton]
  have hfz_eq : fullCycleType (swap u₁.succ 0 * ext0 z₀) = v ::ₘ c_rem := by
    rw [hoL_z, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
    have hcancel : fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
      calc fullCycleType (swap u₁.succ 0 * ext0 z₀) + {v - 1}
          = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
        _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hdim : d - 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨ext0 x₀ * swap (y₀ u₁).succ 0, ext0 y₀, swap u₁.succ 0 * ext0 z₀, 0,
    hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, hy0, by rw [hz0, hoL_z]; omega⟩
  have hcard_eq : (1 ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx_eq

/-- Case 3a of `universal_multiTree_edgeAt`: `2 ≤ w`, `2 ≤ v`, and every element of `b_rem` is `1`. -/
private lemma edgeAt_of_all_ones_left {d w v : ℕ} {b_rem c_rem : Multiset ℕ}
    (hw2 : 2 ≤ w) (hv2 : 2 ≤ v)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : w + b_rem.sum = d) (hcsum : v + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) (h1 : 1 ∈ b_rem ∨ 1 ∈ c_rem)
    (hall1 : ∀ x ∈ b_rem, x = 1) :
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  have hgcd : ((w ::ₘ b_rem) + (v ::ₘ c_rem)).gcd = 1 := by
    apply multiset_gcd_eq_one_of_mem_one
    rcases h1 with h1b | h1c
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1b))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem h1c))
  have hcard_eq : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree d (w ::ₘ b_rem) (v ::ₘ c_rem) := by
    apply universal_multiTree ((w ::ₘ b_rem).card + (v ::ₘ c_rem).card) rfl
      (by simp) (by simp)
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | hxb
      · omega
      · exact hbr_pos x hxb
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hyc
      · omega
      · exact hcr_pos y hyc
    · simp only [Multiset.sum_cons]; exact hbsum
    · simp only [Multiset.sum_cons]; exact hcsum
    · rw [hgcd, one_mul, hcard_eq]; exact hle
  rcases hmt with ⟨x, y, z, _, hxyz, htr, _, hfx, hfy, hfz, _, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfz ▸ Multiset.mem_cons_self v c_rem) with ⟨u₀, hu₀⟩
  have hex : ∃ u : Fin d, z.SameCycle u₀ u ∧ oL y u = w := by
    by_contra hnone
    push Not at hnone
    have hy_fix : ∀ u : Fin d, z.SameCycle u₀ u → y u = u := by
      intro u hsc
      have hmem : oL y u ∈ w ::ₘ b_rem := hfy ▸ oL_mem_fullCycleType y u
      rcases Multiset.mem_cons.mp hmem with heq | hbr
      · exact absurd heq (hnone u hsc)
      · exact (oL_eq_one_iff y u).mp (hall1 _ hbr)
    -- The z-orbit of u₀ is closed under y and z, hence equals Fin d by transitivity
    let K : Subgroup (Perm (Fin d)) := {
      carrier := { g | ∀ u, z.SameCycle u₀ u ↔ z.SameCycle u₀ (g u) }
      mul_mem' := fun ha hb u => (hb u).trans (ha _)
      one_mem' := fun _ => Iff.rfl
      inv_mem' := fun {a} ha u => by have := (ha (a⁻¹ u)).symm; simpa using this
    }
    have hleK : Subgroup.closure ({y, z} : Set (Perm (Fin d))) ≤ K := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with hg | hg
      · rw [hg]; intro u
        constructor
        · intro hsc; rw [hy_fix u hsc]; exact hsc
        · intro hsc
          have hyu_fix := hy_fix (y u) hsc
          have : y u = u := y.injective hyu_fix
          rwa [this] at hsc
      · rw [hg]; intro u
        constructor
        · intro hsc; exact hsc.trans ⟨1, by simp⟩
        · intro hsc; exact hsc.trans ⟨-1, by simp⟩
    rcases exists_mem_oL_of_mem_fullCycleType (hfy ▸ Multiset.mem_cons_self w b_rem) with ⟨ew, hew⟩
    rcases ((transitive_iff_yz hxyz).mp htr) u₀ ew with ⟨g, hg, hge⟩
    have hsc_ew : z.SameCycle u₀ ew := hge ▸ (hleK hg u₀).mp (SameCycle.refl z u₀)
    have h1_ew : oL y ew = 1 := (oL_eq_one_iff y ew).mpr (hy_fix ew hsc_ew)
    omega
  rcases hex with ⟨u, hsc, hyu⟩
  exact ⟨x, y, z, u, hxyz, htr, hfx, hfy, hfz, hyu, by rw [← oL_of_sameCycle hsc, hu₀]⟩

/-- Case 3c of `universal_multiTree_edgeAt`: `w = 2`, `v = 2`, `1 ∈ b_rem`, `c_rem ≠ 0`, `f ≥ 4`. -/
private lemma edgeAt_of_two_two {d : ℕ} {b_rem c_rem : Multiset ℕ}
    (hf4 : 4 ≤ b_rem.card + c_rem.card + 1)
    (hcr_ne : c_rem ≠ 0) (h1b : 1 ∈ b_rem)
    (hbr_pos : ∀ x ∈ b_rem, 0 < x) (hcr_pos : ∀ y ∈ c_rem, 0 < y)
    (hbsum : 2 + b_rem.sum = d) (hcsum : 2 + c_rem.sum = d)
    (hle : b_rem.card + c_rem.card + 1 ≤ d) :
    HasMultiTreeEdgeAt d (2 ::ₘ b_rem) (2 ::ₘ c_rem) 2 2 := by
  let b_sub := b_rem.erase 1
  have hb_eq : 1 ::ₘ b_sub = b_rem := Multiset.cons_erase h1b
  have hb_card : b_sub.card + 1 = b_rem.card := by
    have := congrArg Multiset.card hb_eq; simp only [Multiset.card_cons] at this; omega
  have hb_sum : 1 + b_sub.sum = b_rem.sum := by
    have := congrArg Multiset.sum hb_eq; simp only [Multiset.sum_cons] at this; omega
  have hgcd : ((1 ::ₘ b_sub) + c_rem).gcd = 1 :=
    multiset_gcd_eq_one_of_mem_one (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self 1 b_sub)))
  have hcard0 : (1 ::ₘ b_sub).card + c_rem.card - 1 = b_rem.card + c_rem.card - 1 := by
    simp only [Multiset.card_cons]; omega
  have hmt : HasMultiTree (d - 2) (1 ::ₘ b_sub) c_rem := by
    apply universal_multiTree ((1 ::ₘ b_sub).card + c_rem.card) rfl
      (by simp) hcr_ne
    · intro x hx; exact hbr_pos x (hb_eq ▸ hx)
    · exact hcr_pos
    · rw [hb_eq]; omega
    · omega
    · rw [hgcd, one_mul, hcard0]; omega
  rcases hmt with ⟨x₀, y₀, z₀, g, hxyz₀, htr₀, hgoL, hfx₀, hfy₀, hfz₀, hyf₀, _⟩
  rcases exists_mem_oL_of_mem_fullCycleType (hfy₀ ▸ Multiset.mem_cons_self 1 b_sub) with ⟨u₀, hu₀⟩
  rcases hyf₀ u₀ with ⟨u₁, hyu₁, hxu₁⟩
  have hoL_y1 : oL y₀ u₁ = 1 := by rw [← oL_of_sameCycle hyu₁, hu₀]
  have hy1_fix : y₀ u₁ = u₁ := (oL_eq_one_iff y₀ u₁).mp hoL_y1
  have hoL_x1 : oL x₀ (y₀ u₁) = b_rem.card + c_rem.card - 1 := by
    rw [← oL_of_sameCycle hxu₁, hgoL, hcard0]
  -- Step 1: lift_opW at u₁ increases y-cycle 1 -> 2, adds black leaf 1 at dart 0
  have hW := lift_opW hxyz₀ htr₀ u₁
  rcases hW with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, hy1_0, hz1_0, _, _, _, _⟩
  let x₁ := ext0 x₀ * swap (y₀ u₁).succ 0
  let y₁ := ext0 y₀ * swap u₁.succ 0
  let z₁ := ext0 z₀
  have hfx₁_eq : fullCycleType x₁ =
      (b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₁ + {oL x₀ (y₀ u₁)} = fullCycleType x₀ + {oL x₀ (y₀ u₁) + 1} at hfx₁
    rw [hoL_x1, hfx₀, hcard0] at hfx₁
    have hrep : d - 2 - (b_rem.card + c_rem.card - 1) = d - (b_rem.card + c_rem.card + 1) := by omega
    have hinc : b_rem.card + c_rem.card - 1 + 1 = b_rem.card + c_rem.card := by omega
    rw [hrep, hinc] at hfx₁
    have hcancel : fullCycleType x₁ + {b_rem.card + c_rem.card - 1} =
        ((b_rem.card + c_rem.card) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card - 1} := by
      calc fullCycleType x₁ + {b_rem.card + c_rem.card - 1}
          = ((b_rem.card + c_rem.card - 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := hfx₁
        _ = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card - 1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₁_eq : fullCycleType y₁ = 2 ::ₘ b_sub := by
    change fullCycleType y₁ + {oL y₀ u₁} = fullCycleType y₀ + {oL y₀ u₁ + 1} at hfy₁
    rw [hoL_y1, hfy₀] at hfy₁
    have hcancel : fullCycleType y₁ + {1} = (2 ::ₘ b_sub) + {1} := by
      calc fullCycleType y₁ + {1} = (1 ::ₘ b_sub) + {2} := hfy₁
        _ = (2 ::ₘ b_sub) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfz₁_eq : fullCycleType z₁ = 1 ::ₘ c_rem := by
    change fullCycleType z₁ = fullCycleType z₀ + {1} at hfz₁
    rw [hfz₁, hfz₀, multiset_add_singleton]
  have hy1_apply0 : y₁ 0 = u₁.succ := by
    simp only [y₁, Perm.mul_apply, swap_apply_right, ext0_succ, hy1_fix]
  have hoL_x1_y10 : oL x₁ (y₁ 0) = b_rem.card + c_rem.card := by
    rw [hy1_apply0]
    have hx1_eq : x₁ = ext0 x₀ * swap u₁.succ 0 := by simp only [x₁, hy1_fix]
    rw [hx1_eq, oL_mul_swap_left (ext0 x₀) (ext0_not_sameCycle_zero x₀ u₁),
      ext0_oL_succ, ext0_oL_zero]
    rw [hy1_fix] at hoL_x1
    omega
  -- Step 2: lift_opB at dart 0 increases z-cycle 1 -> 2, adds white leaf 1, preserves y-cycle 2 at 0.succ
  have hB := lift_opB hxyz₁ htr₁ 0
  rcases hB with ⟨hxyz₂, htr₂, hfx₂, hfy₂, hfz₂, _, _, _, _, hz2_same, hy2_pres⟩
  let x₂ := ext0 x₁ * swap (y₁ 0).succ 0
  let y₂ := ext0 y₁
  let z₂ := swap (0 : Fin (d - 2 + 1)).succ 0 * ext0 z₁
  have hfx₂_eq : fullCycleType x₂ =
      (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
    change fullCycleType x₂ + {oL x₁ (y₁ 0)} = fullCycleType x₁ + {oL x₁ (y₁ 0) + 1} at hfx₂
    rw [hoL_x1_y10, hfx₁_eq] at hfx₂
    have hcancel : fullCycleType x₂ + {b_rem.card + c_rem.card} =
        ((b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
        {b_rem.card + c_rem.card} := by
      calc fullCycleType x₂ + {b_rem.card + c_rem.card}
          = ((b_rem.card + c_rem.card) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card + 1} := hfx₂
        _ = ((b_rem.card + c_rem.card + 1) ::ₘ
              Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1) +
            {b_rem.card + c_rem.card} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hfy₂_eq : fullCycleType y₂ = 2 ::ₘ b_rem := by
    change fullCycleType y₂ = fullCycleType y₁ + {1} at hfy₂
    rw [hfy₂, hfy₁_eq, ← hb_eq, multiset_add_singleton, Multiset.cons_swap]
  have hfz₂_eq : fullCycleType z₂ = 2 ::ₘ c_rem := by
    change fullCycleType z₂ + {oL z₁ 0} = fullCycleType z₁ + {oL z₁ 0 + 1} at hfz₂
    rw [hz1_0, hfz₁_eq] at hfz₂
    have hcancel : fullCycleType z₂ + {1} = (2 ::ₘ c_rem) + {1} := by
      calc fullCycleType z₂ + {1} = (1 ::ₘ c_rem) + {2} := hfz₂
        _ = (2 ::ₘ c_rem) + {1} := multiset_cons_add_singleton _ _ _
    exact add_right_cancel hcancel
  have hoL_y2 : oL y₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hy2_pres 0).1
    rw [this, hy1_0, hoL_y1]
  have hoL_z2 : oL z₂ (0 : Fin (d - 2 + 1)).succ = 2 := by
    have := (hz2_same 0 (SameCycle.refl z₁ 0)).1
    rw [this, hz1_0]
  have hdim : d - 2 + 1 + 1 = d := by omega
  apply edgeAt_cast hdim
  refine ⟨x₂, y₂, z₂, (0 : Fin (d - 2 + 1)).succ, hxyz₂, htr₂, ?_, hfy₂_eq, hfz₂_eq, hoL_y2, hoL_z2⟩
  have hcard_eq : (2 ::ₘ b_rem).card + (2 ::ₘ c_rem).card - 1 = b_rem.card + c_rem.card + 1 := by
    simp only [Multiset.card_cons]; omega
  rw [hcard_eq, show d - 2 + 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
  exact hfx₂_eq

/-- Universal Multi-Tree Marked-Edge Theorem: every genus-0 multi-tree profile `(w :: b_rem, v :: c_rem)`
    with `f = |b_rem| + |c_rem| + 1 ≥ 3`, `w + v ≥ 3`, and a reserved leaf `1 ∈ b_rem ∨ 1 ∈ c_rem`
    admits a transitive realization containing a dart of white degree `w` and black degree `v`. -/
private lemma universal_multiTree_edgeAt :
    ∀ (d : ℕ) {w v : ℕ} {b_rem c_rem : Multiset ℕ},
    3 ≤ b_rem.card + c_rem.card + 1 →
    1 ≤ w → 1 ≤ v → 3 ≤ w + v →
    (∀ x ∈ b_rem, 0 < x) → (∀ y ∈ c_rem, 0 < y) →
    w + b_rem.sum = d → v + c_rem.sum = d →
    b_rem.card + c_rem.card + 1 ≤ d →
    (1 ∈ b_rem ∨ 1 ∈ c_rem) →
    HasMultiTreeEdgeAt d (w ::ₘ b_rem) (v ::ₘ c_rem) w v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro w v b_rem c_rem hf3 hw1 hv1 hwv3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hw_one : w = 1
    · subst hw_one
      exact edgeAt_of_w_eq_one (by omega) hf3 hbr_pos hcr_pos hbsum hcsum hle h1
    by_cases hv_one : v = 1
    · subst hv_one
      exact edgeAt_symm (edgeAt_of_w_eq_one (by omega) (by omega) hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm)
    have hw2 : 2 ≤ w := by omega
    have hv2 : 2 ≤ v := by omega
    by_cases hall_b : ∀ x ∈ b_rem, x = 1
    · exact edgeAt_of_all_ones_left hw2 hv2 hbr_pos hcr_pos hbsum hcsum hle h1 hall_b
    by_cases hall_c : ∀ y ∈ c_rem, y = 1
    · exact edgeAt_symm (edgeAt_of_all_ones_left hv2 hw2 hcr_pos hbr_pos hcsum hbsum
        (by omega) h1.symm hall_c)
    push Not at hall_b hall_c
    rcases hall_b with ⟨x_big, hx_big_mem, hx_big_ne1⟩
    rcases hall_c with ⟨y_big, hy_big_mem, hy_big_ne1⟩
    have hx_big2 : 2 ≤ x_big := by have := hbr_pos x_big hx_big_mem; omega
    have hy_big2 : 2 ≤ y_big := by have := hcr_pos y_big hy_big_mem; omega
    have hbr_ne : b_rem ≠ 0 := multiset_ne_zero_of_mem hx_big_mem
    have hcr_ne : c_rem ≠ 0 := multiset_ne_zero_of_mem hy_big_mem
    -- Since both b_rem and c_rem contain an element ≥ 2, and one contains 1, f ≥ 4
    have hf4 : 4 ≤ b_rem.card + c_rem.card + 1 := by
      rcases h1 with h1b | h1c
      · have hne : x_big ≠ 1 := by omega
        have hmem2 : x_big ∈ b_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hx_big_mem
        have hcb : 2 ≤ b_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1b)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcc : 1 ≤ c_rem.card := Multiset.card_pos.mpr hcr_ne
        omega
      · have hne : y_big ≠ 1 := by omega
        have hmem2 : y_big ∈ c_rem.erase 1 := (Multiset.mem_erase_of_ne hne).mpr hy_big_mem
        have hcc : 2 ≤ c_rem.card := by
          have hce := congrArg Multiset.card (Multiset.cons_erase h1c)
          simp only [Multiset.card_cons] at hce
          have hcp := Multiset.card_pos.mpr (multiset_ne_zero_of_mem hmem2)
          omega
        have hcb : 1 ≤ b_rem.card := Multiset.card_pos.mpr hbr_ne
        omega
    by_cases hs_pos : b_rem.card + c_rem.card + 1 < d
    · -- Case 3b / 3c: s ≥ 1
      by_cases hwv5 : 5 ≤ w + v
      · -- Case 3b: peel a parallel digon on the marked edge via lift_opA
        have hprev : HasMultiTreeEdgeAt (d - 1) ((w - 1) ::ₘ b_rem) ((v - 1) ::ₘ c_rem) (w - 1) (v - 1) :=
          ih (d - 1) (by omega) hf3 (by omega) (by omega) (by omega) hbr_pos hcr_pos
            (by omega) (by omega) (by omega) h1
        rcases hprev with ⟨x₀, y₀, z₀, u₀, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu₀, hzu₀⟩
        have hA := lift_opA hxyz₀ htr₀ u₀
        rcases hA with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, hy1_same, _, hz1_same⟩
        have hcard0 : ((w - 1) ::ₘ b_rem).card + ((v - 1) ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hcard1 : (w ::ₘ b_rem).card + (v ::ₘ c_rem).card - 1 =
            b_rem.card + c_rem.card + 1 := by simp only [Multiset.card_cons]; omega
        have hfx_eq : fullCycleType (swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0) =
            (b_rem.card + c_rem.card + 1) ::ₘ Multiset.replicate (d - (b_rem.card + c_rem.card + 1)) 1 := by
          rw [hfx₁, hfx₀, hcard0]
          have hrep : d - (b_rem.card + c_rem.card + 1) = (d - 1 - (b_rem.card + c_rem.card + 1)) + 1 := by omega
          rw [hrep, Multiset.replicate_add, Multiset.replicate_one, Multiset.cons_add]
        have hfy_eq : fullCycleType (swap u₀.succ 0 * ext0 y₀) = w ::ₘ b_rem := by
          rw [hyu₀, hfy₀, show w - 1 + 1 = w by omega] at hfy₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1} = (w ::ₘ b_rem) + {w - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 y₀) + {w - 1}
                = ((w - 1) ::ₘ b_rem) + {w} := hfy₁
              _ = (w ::ₘ b_rem) + {w - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hfz_eq : fullCycleType (ext0 z₀ * swap u₀.succ 0) = v ::ₘ c_rem := by
          rw [hzu₀, hfz₀, show v - 1 + 1 = v by omega] at hfz₁
          have hcancel : fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1} = (v ::ₘ c_rem) + {v - 1} := by
            calc fullCycleType (ext0 z₀ * swap u₀.succ 0) + {v - 1}
                = ((v - 1) ::ₘ c_rem) + {v} := hfz₁
              _ = (v ::ₘ c_rem) + {v - 1} := multiset_cons_add_singleton _ _ _
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨swap u₀.succ 0 * ext0 x₀ * swap u₀.succ 0, swap u₀.succ 0 * ext0 y₀,
          ext0 z₀ * swap u₀.succ 0, u₀.succ, hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · rw [hcard1, show d - 1 + 1 - (b_rem.card + c_rem.card + 1) = d - (b_rem.card + c_rem.card + 1) by omega]
          exact hfx_eq
        · have := (hy1_same u₀ (SameCycle.refl y₀ u₀)).1; rw [this, hyu₀]; omega
        · have := (hz1_same u₀ (SameCycle.refl z₀ u₀)).1; rw [this, hzu₀]; omega
      · -- Case 3c: w = 2 and v = 2
        have hw_eq2 : w = 2 := by omega
        have hv_eq2 : v = 2 := by omega
        subst hw_eq2; subst hv_eq2
        rcases h1 with h1b | h1c
        · exact edgeAt_of_two_two hf4 hcr_ne h1b hbr_pos hcr_pos hbsum hcsum hle
        · exact edgeAt_symm (edgeAt_of_two_two (by omega) hbr_ne h1c hcr_pos hbr_pos
            hcsum hbsum (by omega))
    · -- Case 3d: pure tree (s = 0, d = f ≥ 4), peel a leaf off an unmarked vertex ≥ 2
      have hdf : d = b_rem.card + c_rem.card + 1 := by omega
      -- Helper for peeling 1 ∈ b_rem off y_big ∈ c_rem (≥ 2) via lift_opB
      have hpeel_left : ∀ {w' v' : ℕ} {br cr : Multiset ℕ},
          2 ≤ w' → 2 ≤ v' → 4 ≤ br.card + cr.card + 1 →
          d = br.card + cr.card + 1 →
          (∀ x ∈ br, 0 < x) → (∀ y ∈ cr, 0 < y) →
          w' + br.sum = d → v' + cr.sum = d →
          1 ∈ br → (∃ y ∈ cr, 2 ≤ y) →
          HasMultiTreeEdgeAt d (w' ::ₘ br) (v' ::ₘ cr) w' v' := by
        intro w' v' br cr hw'2 hv'2 hf'4 hdf' hbr' hcr' hbs' hcs' h1br ⟨yb, hyb_mem, hyb2⟩
        let br_sub := br.erase 1
        let cr_sub := (yb - 1) ::ₘ (cr.erase yb)
        have hbr_eq : 1 ::ₘ br_sub = br := Multiset.cons_erase h1br
        have hcr_eq : yb ::ₘ (cr.erase yb) = cr := Multiset.cons_erase hyb_mem
        have hbr_card : br_sub.card + 1 = br.card := by
          have := congrArg Multiset.card hbr_eq; simp only [Multiset.card_cons] at this; omega
        have hcr_card : cr_sub.card = cr.card := by
          have := congrArg Multiset.card hcr_eq
          simp only [cr_sub, Multiset.card_cons] at this ⊢; omega
        have hbr_sum : 1 + br_sub.sum = br.sum := by
          have := congrArg Multiset.sum hbr_eq; simp only [Multiset.sum_cons] at this; omega
        have hcr_sum : cr_sub.sum + 1 = cr.sum := by
          have := congrArg Multiset.sum hcr_eq
          simp only [cr_sub, Multiset.sum_cons] at this ⊢; omega
        -- Every pure tree with w' ≥ 2, v' ≥ 2 contains a leaf in br_sub ∨ cr_sub
        have h1_sub : 1 ∈ br_sub ∨ 1 ∈ cr_sub := by
          by_contra hno1
          push Not at hno1
          have hge2_sum : ∀ {s : Multiset ℕ}, (∀ x ∈ s, 2 ≤ x) → 2 * s.card ≤ s.sum := by
            intro s hs
            induction s using Multiset.induction_on with
            | empty => simp
            | cons a t iht =>
              simp only [Multiset.card_cons, Multiset.sum_cons]
              have ha := hs a (Multiset.mem_cons_self _ _)
              have ht := iht (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
              omega
          have hsb2 : 2 * br_sub.card ≤ br_sub.sum := hge2_sum (fun x hx => by
            have hxp := hbr' x (Multiset.mem_of_mem_erase hx)
            have hx1 : x ≠ 1 := fun h => hno1.1 (h ▸ hx)
            omega)
          have hsc2 : 2 * cr_sub.card ≤ cr_sub.sum := hge2_sum (fun y hy => by
            have hyp : 0 < y := by
              rcases Multiset.mem_cons.mp hy with rfl | hy2
              · omega
              · exact hcr' y (Multiset.mem_of_mem_erase hy2)
            have hy1 : y ≠ 1 := fun h => hno1.2 (h ▸ hy)
            omega)
          omega
        have hprev : HasMultiTreeEdgeAt (d - 1) (w' ::ₘ br_sub) (v' ::ₘ cr_sub) w' v' := by
          apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          · intro x hx; exact hbr' x (Multiset.mem_of_mem_erase hx)
          · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | hy2
            · omega
            · exact hcr' y (Multiset.mem_of_mem_erase hy2)
          · omega
          · omega
          · omega
          · exact h1_sub
        rcases hprev with ⟨x₀, y₀, z₀, u_edge, hxyz₀, htr₀, hfx₀, hfy₀, hfz₀, hyu, hzu⟩
        have hcard0 : (w' ::ₘ br_sub).card + (v' ::ₘ cr_sub).card - 1 = d - 1 := by
          simp only [Multiset.card_cons]; omega
        have hfx0_sing : fullCycleType x₀ = {d - 1} := by
          rw [hfx₀, hcard0, Nat.sub_self, Multiset.replicate_zero]; rfl
        have hfz0_form : fullCycleType z₀ = oL z₀ u_edge ::ₘ (yb - 1) ::ₘ (cr.erase yb) := by
          rw [hzu, hfz₀]
        rcases exists_other_elem_of_fullCycleType z₀ u_edge hfz0_form with ⟨u₀, hnot_sc, hu₀⟩
        have hoL_x0 : oL x₀ (y₀ u₀) = d - 1 := oL_eq_of_fullCycleType_singleton hfx0_sing (y₀ u₀)
        have hB := lift_opB hxyz₀ htr₀ u₀
        rcases hB with ⟨hxyz₁, htr₁, hfx₁, hfy₁, hfz₁, _, _, _, hz1_other, _, hy1_pres⟩
        have hfx_eq : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) = {d} := by
          rw [hoL_x0, hfx0_sing] at hfx₁
          have hinc : d - 1 + 1 = d := by omega
          have hcancel : fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1} = {d} + {d - 1} := by
            calc fullCycleType (ext0 x₀ * swap (y₀ u₀).succ 0) + {d - 1}
                = {d - 1} + {d - 1 + 1} := hfx₁
              _ = {d} + {d - 1} := by rw [hinc, add_comm]
          exact add_right_cancel hcancel
        have hfy_eq : fullCycleType (ext0 y₀) = w' ::ₘ br := by
          rw [hfy₁, hfy₀, ← hbr_eq, multiset_add_singleton, Multiset.cons_swap]
        have hfz_eq : fullCycleType (swap u₀.succ 0 * ext0 z₀) = v' ::ₘ cr := by
          rw [hu₀, hfz₀, show yb - 1 + 1 = yb by omega] at hfz₁
          have hcancel : fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1} =
              (v' ::ₘ cr) + {yb - 1} := by
            calc fullCycleType (swap u₀.succ 0 * ext0 z₀) + {yb - 1}
                = (v' ::ₘ (yb - 1) ::ₘ cr.erase yb) + {yb} := hfz₁
              _ = v' ::ₘ (((yb - 1) ::ₘ cr.erase yb) + {yb}) := by rw [Multiset.cons_add]
              _ = v' ::ₘ ((yb ::ₘ cr.erase yb) + {yb - 1}) := by rw [multiset_cons_add_singleton]
              _ = (v' ::ₘ cr) + {yb - 1} := by rw [hcr_eq, Multiset.cons_add]
          exact add_right_cancel hcancel
        have hdim : d - 1 + 1 = d := by omega
        apply edgeAt_cast hdim
        refine ⟨ext0 x₀ * swap (y₀ u₀).succ 0, ext0 y₀, swap u₀.succ 0 * ext0 z₀, u_edge.succ,
          hxyz₁, htr₁, ?_, hfy_eq, hfz_eq, ?_, ?_⟩
        · have hcard1 : (w' ::ₘ br).card + (v' ::ₘ cr).card - 1 = d := by
            simp only [Multiset.card_cons]; omega
          rw [hcard1, show d - 1 + 1 - d = 0 by omega, Multiset.replicate_zero]; exact hfx_eq
        · rw [(hy1_pres u_edge).1, hyu]
        · rw [(hz1_other u_edge (fun h => hnot_sc h.symm)).1, hzu]
      rcases h1 with h1b | h1c
      · exact hpeel_left hw2 hv2 hf4 hdf hbr_pos hcr_pos hbsum hcsum h1b ⟨y_big, hy_big_mem, hy_big2⟩
      · exact edgeAt_symm (hpeel_left hv2 hw2 (by omega) (by omega) hcr_pos hbr_pos
          hcsum hbsum h1c ⟨x_big, hx_big_mem, hx_big2⟩)

/-- Given `sc ∈ [f₁ - c_off - (v - 2), f₁ + s - c_off - 2]` and `sb ∈ [A_b(sc), B_b(sc)]`,
    there exists `s₁ ∈ [0, s]` yielding valid merged degrees `(w₁, v₁)` with
    `1 ≤ w₁ ≤ w - 1`, `1 ≤ v₁ ≤ v - 1`, and `3 ≤ w₁ + v₁ ≤ w + v - 3`. -/
private lemma choose_s1_valid {f₁ s w v b_off c_off sb sc : ℕ}
    (hf1 : 5 ≤ f₁) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hbo : b_off ≤ 1) (_hco : c_off ≤ 1)
    (hsc_lo : f₁ ≤ sc + c_off + v - 2) (hsc_hi : sc + c_off + 2 ≤ f₁ + s)
    (hsb_lo : f₁ + (if f₁ ≤ sc + c_off + 1 then sc + c_off + 1 - f₁ else 0) ≤ sb + b_off + (w - 1))
    (hsb_hi : sb + b_off + 1 ≤ f₁ + min s (sc + c_off + v - 1 - f₁)) :
    ∃ s₁ : ℕ, s₁ ≤ s ∧
      sb + b_off + 1 ≤ f₁ + s₁ ∧ f₁ + s₁ ≤ sb + b_off + (w - 1) ∧
      sc + c_off + 1 ≤ f₁ + s₁ ∧ f₁ + s₁ ≤ sc + c_off + (v - 1) ∧
      sb + sc + b_off + c_off + 3 ≤ 2 * (f₁ + s₁) ∧
      2 * (f₁ + s₁) + 3 ≤ sb + sc + b_off + c_off + w + v := by
  let s1_lo := if f₁ ≤ sc + c_off + 1 then sc + c_off + 1 - f₁ else 0
  let s1_hi := min s (sc + c_off + v - 1 - f₁)
  have hlo_hi : s1_lo + 1 ≤ s1_hi := by
    simp only [s1_lo, s1_hi]; split_ifs <;> omega
  have hhi_le : s1_hi ≤ s := Nat.min_le_left _ _
  have hlo_c_ge : sc + c_off + 1 ≤ f₁ + s1_lo := by simp only [s1_lo]; split_ifs <;> omega
  have hhi_c_le : f₁ + s1_hi ≤ sc + c_off + (v - 1) := by simp only [s1_hi]; omega
  by_cases h1 : f₁ + s1_lo ≤ sb + b_off + (w - 1) ∧
      sb + b_off + 1 ≤ f₁ + s1_lo ∧
      sb + sc + b_off + c_off + 3 ≤ 2 * (f₁ + s1_lo)
  · refine ⟨s1_lo, by omega, h1.2.1, h1.1, hlo_c_ge, by omega, h1.2.2, by omega⟩
  · by_cases h2 : f₁ + s1_hi ≤ sb + b_off + (w - 1) ∧
        sb + b_off + 1 ≤ f₁ + s1_hi ∧
        2 * (f₁ + s1_hi) + 3 ≤ sb + sc + b_off + c_off + w + v
    · refine ⟨s1_hi, hhi_le, h2.2.1, h2.1, by omega, hhi_c_le, by omega, h2.2.2⟩
    · by_cases h3 : sb + b_off + 1 ≤ f₁ + (s1_lo + 1)
      · refine ⟨s1_lo + 1, by omega, h3, by omega, by omega, by omega, by omega, by omega⟩
      · let s1_mid := sb + b_off + 1 - f₁
        by_cases h4 : s1_mid < s1_hi
        · by_cases h5 : sb + sc + b_off + c_off + 3 ≤ 2 * (f₁ + s1_mid)
          · refine ⟨s1_mid, by omega, by omega, by omega, by omega, by omega, h5, by omega⟩
          · refine ⟨s1_mid + 1, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
        · exfalso; omega

/-- Pair (1, 2) no-jump impossibility in the `(q, c, b)` orientation (`1_c ∈ T₁, 1_b ∈ T₂`)
    requiring only `Lc[0] ≤ 2` (tail-mean `S_C - 2`) and the bare mean bound `k * S_B ≤ B * Mb`. -/
private lemma nojump_12_asym {p q s w v B C S_B S_C k j Mb Mc : ℕ}
    (hp5 : 5 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hBC : B + C = p + q - 4) (hkj : k + j = q - 3)
    (hkB : k < B) (hjC : j < C)
    (hSB : S_B + w + 1 = p + q + s)
    (hSC : S_C + v + 1 = p + q + s)
    (hMb_mean : k * S_B ≤ B * Mb)
    (hTMc : j * (S_C - 2) ≤ (C - 1) * Mc)
    (hMc : Mc + v ≤ q) (hMb : Mb + w ≤ q + 1) : False := by
  have h1 : (k : ℤ) * (p : ℤ) ≤ ((B - k : ℕ) : ℤ) * ((q : ℤ) - 2) := by
    have h1a : (k : ℤ) * (S_B : ℤ) ≤ (B : ℤ) * (Mb : ℤ) := by
      have := Nat.cast_le (α := ℤ).mpr hMb_mean; push_cast at this; exact this
    have hBsplit : (B : ℤ) = (k : ℤ) + ((B - k : ℕ) : ℤ) := by omega
    have hdiff : (p : ℤ) ≤ (S_B : ℤ) - (Mb : ℤ) := by omega
    have hMb_le : (Mb : ℤ) ≤ (q : ℤ) - 2 := by omega
    have hk0 : (0 : ℤ) ≤ k := by omega
    have hx0 : (0 : ℤ) ≤ ((B - k : ℕ) : ℤ) := by omega
    nlinarith only [h1a, hBsplit, hdiff, hMb_le, hk0, hx0]
  have h2 : (j : ℤ) * ((p : ℤ) - 1) ≤ ((C - 1 - j : ℕ) : ℤ) * ((q : ℤ) - 3) := by
    have h2a : (j : ℤ) * ((S_C : ℤ) - 2) ≤ ((C - 1 : ℕ) : ℤ) * (Mc : ℤ) := by
      have hcast : ((j * (S_C - 2) : ℕ) : ℤ) ≤ (((C - 1) * Mc : ℕ) : ℤ) := Nat.cast_le.mpr hTMc
      push_cast at hcast
      have hsub : ((S_C - 2 : ℕ) : ℤ) = (S_C : ℤ) - 2 := by omega
      rwa [hsub] at hcast
    have hCsplit : ((C - 1 : ℕ) : ℤ) = (j : ℤ) + ((C - 1 - j : ℕ) : ℤ) := by omega
    have hdiff : (p : ℤ) - 1 ≤ (S_C : ℤ) - 2 - (Mc : ℤ) := by omega
    have hMc_le : (Mc : ℤ) ≤ (q : ℤ) - 3 := by omega
    have hj0 : (0 : ℤ) ≤ j := by omega
    have hy0 : (0 : ℤ) ≤ ((C - 1 - j : ℕ) : ℤ) := by omega
    nlinarith only [h2a, hCsplit, hdiff, hMc_le, hj0, hy0]
  have hsum_kj : (k : ℤ) + (j : ℤ) = (q : ℤ) - 3 := by omega
  have hsum_xy : ((B - k : ℕ) : ℤ) + ((C - 1 - j : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
  have hle_ky : (q : ℤ) + (k : ℤ) + ((C - 1 - j : ℕ) : ℤ) ≤ (p : ℤ) + 1 := by
    nlinarith only [h1, h2, hsum_kj, hsum_xy]
  have hky1 : k + (C - 1 - j) ≤ 1 := by omega
  by_cases hk0 : k = 0
  · have hj_eq : (j : ℤ) = (q : ℤ) - 3 := by omega
    have hy_le : ((C - 1 - j : ℕ) : ℤ) ≤ 1 := by omega
    have hpz : (5 : ℤ) ≤ p := by omega
    have hqz : (5 : ℤ) ≤ q := by omega
    nlinarith only [h2, hj_eq, hy_le, hpz, hqz]
  · have hk1 : k = 1 := by omega
    have hy0 : ((C - 1 - j : ℕ) : ℤ) = 0 := by omega
    have hj_ge : (1 : ℤ) ≤ j := by omega
    have hpz : (5 : ℤ) ≤ p := by omega
    nlinarith only [h2, hy0, hj_ge, hpz]

/-- Pair (2, 1) no-jump impossibility via the unified `2 * r` upper dichotomy. -/
private lemma nojump_21_b1 {p q s w v B C S_B S_C k j mb1 mc1 : ℕ}
    (hp5 : 5 ≤ p) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hBC : B + C = p + q - 4) (hkj : k + j = q - 3)
    (hkB : k < B) (hjC : j < C)
    (hSB : S_B + w + 1 = p + q + s)
    (hSC : S_C + v + 1 = p + q + s)
    (hweak_b : mb1 ≤ k + 1 ∨ mb1 + 2 * (B - (k + 1)) ≤ S_B)
    (hweak_c : mc1 ≤ j + 1 ∨ mc1 + 2 * (C - (j + 1)) ≤ S_C)
    (hdich_b : k + 1 < B → mb1 ≤ 2 * (k + 1) ∨ mb1 + 2 * (B - (k + 1)) + 1 ≤ S_B)
    (hdich_c : j + 1 < C → mc1 ≤ 2 * (j + 1) ∨ mc1 + 2 * (C - (j + 1)) + 1 ≤ S_C)
    (hmb : q + s ≤ mb1 + 2) (hmc : q + s ≤ mc1 + 1) : False := by
  have hb_tail : mb1 + 2 * (B - (k + 1)) ≤ S_B := by
    rcases hweak_b with h1 | h2
    · omega
    · exact h2
  have hc_tail : mc1 + 2 * (C - (j + 1)) ≤ S_C := by
    rcases hweak_c with h1 | h2
    · omega
    · exact h2
  have hB_gap : 2 * (B - (k + 1)) + w ≤ p + 1 := by omega
  have hC_gap : 2 * (C - (j + 1)) + v + 1 ≤ p + 1 := by omega
  have hsum_rem : (B - (k + 1)) + (C - (j + 1)) = p - 3 := by omega
  have hwv_eq : w + v = 7 := by omega
  have hB_lt : k + 1 < B := by omega
  have hC_lt : j + 1 < C := by omega
  have hmb_2k : mb1 ≤ 2 * (k + 1) := by
    rcases hdich_b hB_lt with h1 | h2
    · exact h1
    · omega
  have hmc_2j : mc1 ≤ 2 * (j + 1) := by
    rcases hdich_c hC_lt with h1 | h2
    · exact h1
    · omega
  omega

/-- Generalized `realizable_of_6ineq` valid for all `3 ≤ p ≤ q`, `5 ≤ q`, `2 ≤ s`,
    `3 ≤ w`, `3 ≤ v`, `7 ≤ w + v`. -/
private lemma realizable_of_6ineq_p3 {d p q s w v B C S_B S_C : ℕ}
    {b c bp_m cp_m : Multiset ℕ} {Lb Lc : List ℕ}
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hb_decomp : b = w ::ₘ 1 ::ₘ bp_m) (hc_decomp : c = v ::ₘ 1 ::ₘ cp_m)
    (hLb_coe : (Lb : Multiset ℕ) = bp_m) (hLc_coe : (Lc : Multiset ℕ) = cp_m)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hB_eq : B = Lb.length) (hC_eq : C = Lc.length)
    (hSB_eq : S_B = Lb.sum) (hSC_eq : S_C = Lc.sum)
    (hBC_sum : B + C = p + q - 4)
    (hSB_id : S_B + w + 1 = p + q + s)
    (hSC_id : S_C + v + 1 = p + q + s)
    {kb : ℕ} (hkb_lo : (q - 2) - C ≤ kb) (hkb_hi : kb ≤ min B (q - 2))
    (hP1 : q ≤ maxSum Lb kb + 1 + w - 2)
    (hP2 : minSum Lc ((q - 2) - kb) + 2 ≤ q + s)
    (hP3 : minSum Lc ((q - 2) - kb) + 2 ≤ maxSum Lb kb + 1 + w)
    (hQ1 : minSum Lb kb + 3 ≤ q + s)
    (hQ2 : q ≤ maxSum Lc ((q - 2) - kb) + v - 2)
    (hQ3 : minSum Lb kb + 3 ≤ maxSum Lc ((q - 2) - kb) + v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hLb_mem : ∀ x, x ∈ Lb ↔ x ∈ bp_m := fun x => by rw [← Multiset.mem_coe, hLb_coe]
  have hLc_mem : ∀ y, y ∈ Lc ↔ y ∈ cp_m := fun y => by rw [← Multiset.mem_coe, hLc_coe]
  obtain ⟨kc, hkc_eq⟩ : ∃ n, n = (q - 2) - kb := ⟨_, rfl⟩
  rw [← hkc_eq] at hP2 hP3 hQ2 hQ3
  have hkb_le : kb ≤ Lb.length := by omega
  have hkc_le : kc ≤ Lc.length := by omega
  have hkb_kc : kb + kc = q - 2 := by omega
  obtain ⟨mb_v, hmb_v⟩ : ∃ n, n = minSum Lb kb := ⟨_, rfl⟩
  obtain ⟨Mb_v, hMb_v⟩ : ∃ n, n = maxSum Lb kb := ⟨_, rfl⟩
  obtain ⟨mc_v, hmc_v⟩ : ∃ n, n = minSum Lc kc := ⟨_, rfl⟩
  obtain ⟨Mc_v, hMc_v⟩ : ∃ n, n = maxSum Lc kc := ⟨_, rfl⟩
  have hmb_Mb : mb_v ≤ Mb_v := by rw [hmb_v, hMb_v]; exact minSum_le_maxSum hLb_sort hkb_le
  rw [← hmb_v] at hQ1 hQ3
  rw [← hMb_v] at hP1 hP3
  rw [← hmc_v] at hP2 hP3
  rw [← hMc_v] at hQ2 hQ3
  obtain ⟨c_lo_t, hc_lo_t⟩ : ∃ n, n = q + 2 - v := ⟨_, rfl⟩
  obtain ⟨c_hi_t, hc_hi_t⟩ : ∃ n, n = q + s - 2 := ⟨_, rfl⟩
  obtain ⟨c_lo_2, hc_lo_2⟩ : ∃ n, n = mb_v + 3 - v := ⟨_, rfl⟩
  obtain ⟨c_hi_2, hc_hi_2⟩ : ∃ n, n = Mb_v + 1 + w - 2 := ⟨_, rfl⟩
  obtain ⟨L_sc, hL_sc⟩ : ∃ n, n = max c_lo_t c_lo_2 := ⟨_, rfl⟩
  obtain ⟨R_sc, hR_sc⟩ : ∃ n, n = min c_hi_t c_hi_2 := ⟨_, rfl⟩
  have hL_le_R : L_sc ≤ R_sc := by
    rw [hL_sc, hR_sc]
    have h11 : c_lo_t ≤ c_hi_t := by clear * - hq5 hs2 hv3 hc_lo_t hc_hi_t; omega
    have h12 : c_lo_t ≤ c_hi_2 := by clear * - hq5 hw3 hv3 hP1 hc_lo_t hc_hi_2; omega
    have h21 : c_lo_2 ≤ c_hi_t := by clear * - hq5 hs2 hv3 hQ1 hc_lo_2 hc_hi_t; omega
    have h22 : c_lo_2 ≤ c_hi_2 := by clear * - hw3 hv3 hwv7 hmb_Mb hc_lo_2 hc_hi_2; omega
    exact max_le (le_min h11 h12) (le_min h21 h22)
  have hmin_c_le_R : minSum Lc kc ≤ R_sc := by
    rw [← hmc_v, hR_sc]
    exact le_min (by clear * - hs2 hP2 hc_hi_t; omega) (by clear * - hw3 hP3 hc_hi_2; omega)
  have hL_le_max_c : L_sc ≤ maxSum Lc kc := by
    rw [← hMc_v, hL_sc]
    exact max_le (by clear * - hq5 hv3 hQ2 hc_lo_t; omega) (by clear * - hv3 hQ3 hc_lo_2; omega)
  have hstep_c : L_sc ≤ minSum Lc kc ∨ maxSum Lc kc ≤ R_sc ∨ v - 1 ≤ R_sc - L_sc + 1 := by
    by_cases hL0 : L_sc = 0
    · left; rw [hL0]; exact Nat.zero_le _
    · right; right
      have hgap : L_sc + (v - 2) ≤ R_sc := by
        rw [hR_sc]
        rcases le_total c_lo_t c_lo_2 with hle | hle
        · have hLeq : L_sc = c_lo_2 := by rw [hL_sc, max_eq_right hle]
          rw [hLeq] at hL0 ⊢
          exact le_min
            (by clear * - hq5 hs2 hv3 hQ1 hc_lo_2 hc_hi_t hL0; omega)
            (by clear * - hw3 hv3 hwv7 hmb_Mb hc_lo_2 hc_hi_2 hL0; omega)
        · have hLeq : L_sc = c_lo_t := by rw [hL_sc, max_eq_left hle]
          rw [hLeq] at hL0 ⊢
          exact le_min
            (by clear * - hq5 hs2 hv3 hc_lo_t hc_hi_t hL0; omega)
            (by clear * - hq5 hw3 hv3 hP1 hc_lo_t hc_hi_2 hL0; omega)
      clear * - hv3 hgap; omega
  rcases discrete_ivt_sorted hLc_sort (maxGapOk_of_pos_le hLc_pos hLc_le) hkc_le hL_le_R
      hmin_c_le_R hL_le_max_c hstep_c with
    ⟨Sc1, Sc2, hSc_split, hSc_card, hSc_lo, hSc_hi⟩
  obtain ⟨sc, hsc_eq⟩ : ∃ n, n = Sc1.sum := ⟨_, rfl⟩
  rw [← hsc_eq] at hSc_lo hSc_hi
  have hsc_ge_lo1 : c_lo_t ≤ sc := by rw [hL_sc] at hSc_lo; exact le_trans (le_max_left _ _) hSc_lo
  have hsc_ge_lo2 : c_lo_2 ≤ sc := by rw [hL_sc] at hSc_lo; exact le_trans (le_max_right _ _) hSc_lo
  have hsc_le_hi1 : sc ≤ c_hi_t := by rw [hR_sc] at hSc_hi; exact le_trans hSc_hi (min_le_left _ _)
  have hsc_le_hi2 : sc ≤ c_hi_2 := by rw [hR_sc] at hSc_hi; exact le_trans hSc_hi (min_le_right _ _)
  have hsc_lo : q ≤ sc + 0 + v - 2 := by clear * - hq5 hv3 hc_lo_t hsc_ge_lo1; omega
  have hsc_hi : sc + 0 + 2 ≤ q + s := by clear * - hq5 hs2 hc_hi_t hsc_le_hi1; omega
  obtain ⟨s1_lo, hs1_lo⟩ : ∃ n, n = (if q ≤ sc + 1 then sc + 1 - q else 0) := ⟨_, rfl⟩
  obtain ⟨s1_hi, hs1_hi⟩ : ∃ n, n = min s (sc + v - 1 - q) := ⟨_, rfl⟩
  have hs1_gap : s1_lo + 1 ≤ s1_hi := by
    clear * - hq5 hs2 hv3 hsc_lo hsc_hi hs1_lo hs1_hi
    rw [hs1_lo, hs1_hi]; split_ifs <;> omega
  obtain ⟨A_b, hA_b⟩ : ∃ n, n = q + s1_lo - w := ⟨_, rfl⟩
  obtain ⟨B_b, hB_b⟩ : ∃ n, n = q + s1_hi - 2 := ⟨_, rfl⟩
  have hAb_le_Bb : A_b ≤ B_b := by clear * - hq5 hw3 hs1_gap hA_b hB_b; omega
  have hmin_b_le_Bb : minSum Lb kb ≤ B_b := by
    rw [← hmb_v]
    clear * - hq5 hs2 hv3 hQ1 hc_lo_2 hsc_ge_lo2 hsc_lo hs1_hi hB_b
    rw [hB_b, hs1_hi]; omega
  have hAb_le_max_b : A_b ≤ maxSum Lb kb := by
    rw [← hMb_v]
    clear * - hq5 hw3 hP1 hc_hi_2 hsc_le_hi2 hs1_lo hA_b
    rw [hA_b, hs1_lo]; split_ifs <;> omega
  have hstep_b : A_b ≤ minSum Lb kb ∨ maxSum Lb kb ≤ B_b ∨ w - 1 ≤ B_b - A_b + 1 := by
    by_cases hA0 : A_b = 0
    · left; rw [hA0]; exact Nat.zero_le _
    · right; right; clear * - hq5 hw3 hs1_gap hA_b hB_b hA0; omega
  rcases discrete_ivt_sorted hLb_sort (maxGapOk_of_pos_le hLb_pos hLb_le) hkb_le hAb_le_Bb
      hmin_b_le_Bb hAb_le_max_b hstep_b with
    ⟨Sb1, Sb2, hSb_split, hSb_card, hSb_lo, hSb_hi⟩
  obtain ⟨sb, hsb_eq⟩ : ∃ n, n = Sb1.sum := ⟨_, rfl⟩
  rw [← hsb_eq] at hSb_lo hSb_hi
  have hs1_ex := choose_s1_valid (f₁ := q) (s := s) (w := w) (v := v)
    (b_off := 1) (c_off := 0) (sb := sb) (sc := sc)
    hq5 hs2 hw3 hv3 hwv7 le_rfl (by omega) hsc_lo hsc_hi
    (by clear * - hq5 hw3 hA_b hs1_lo hSb_lo; simp only [Nat.add_zero]; rw [← hs1_lo]; omega)
    (by clear * - hq5 hs2 hv3 hB_b hs1_hi hSb_hi; simp only [Nat.add_zero]; rw [← hs1_hi]; omega)
  rcases hs1_ex with ⟨s₁, hs1_le, hw1_lo, hw1_hi, hv1_lo, hv1_hi, hwv1_lo, hwv1_hi⟩
  obtain ⟨d₁, hd₁⟩ : ∃ n, n = q + s₁ := ⟨_, rfl⟩
  obtain ⟨d₂, hd₂⟩ : ∃ n, n = p + (s - s₁) := ⟨_, rfl⟩
  obtain ⟨w₁, hw₁⟩ : ∃ n, n = d₁ - (sb + 1) := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ n, n = w - w₁ := ⟨_, rfl⟩
  obtain ⟨v₁, hv₁⟩ : ∃ n, n = d₁ - sc := ⟨_, rfl⟩
  obtain ⟨v₂, hv₂⟩ : ∃ n, n = v - v₁ := ⟨_, rfl⟩
  have hSb_m : bp_m = Sb1 + Sb2 := by rw [← hLb_coe, hSb_split]
  have hSc_m : cp_m = Sc1 + Sc2 := by rw [← hLc_coe, hSc_split]
  have hSb_card_sum : Sb1.card + Sb2.card = B := by
    have h1 := congrArg Multiset.card hSb_split
    rw [Multiset.coe_card, Multiset.card_add] at h1; clear * - h1 hB_eq; omega
  have hSc_card_sum : Sc1.card + Sc2.card = C := by
    have h1 := congrArg Multiset.card hSc_split
    rw [Multiset.coe_card, Multiset.card_add] at h1; clear * - h1 hC_eq; omega
  have hSb_sum_sum : sb + Sb2.sum = S_B := by
    have h1 := congrArg Multiset.sum hSb_split
    rw [Multiset.sum_coe, Multiset.sum_add] at h1; clear * - h1 hSB_eq hsb_eq; omega
  have hSc_sum_sum : sc + Sc2.sum = S_C := by
    have h1 := congrArg Multiset.sum hSc_split
    rw [Multiset.sum_coe, Multiset.sum_add] at h1; clear * - h1 hSC_eq hsc_eq; omega
  have hpos_Sb1 : ∀ x ∈ Sb1, 0 < x := fun x hx => by
    have h1 := hLb_pos x ((hLb_mem x).mpr (hSb_m ▸ Multiset.mem_add.mpr (Or.inl hx)))
    clear * - h1; omega
  have hpos_Sb2 : ∀ x ∈ Sb2, 0 < x := fun x hx => by
    have h1 := hLb_pos x ((hLb_mem x).mpr (hSb_m ▸ Multiset.mem_add.mpr (Or.inr hx)))
    clear * - h1; omega
  have hpos_Sc1 : ∀ y ∈ Sc1, 0 < y := fun y hy => by
    have h1 := hLc_pos y ((hLc_mem y).mpr (hSc_m ▸ Multiset.mem_add.mpr (Or.inl hy)))
    clear * - h1; omega
  have hpos_Sc2 : ∀ y ∈ Sc2, 0 < y := fun y hy => by
    have h1 := hLc_pos y ((hLc_mem y).mpr (hSc_m ▸ Multiset.mem_add.mpr (Or.inr hy)))
    clear * - h1; omega
  have hf1_eq : (1 ::ₘ Sb1).card + Sc1.card + 1 = q := by
    simp only [Multiset.card_cons]; clear * - hq5 hSb_card hSc_card hkb_kc; omega
  have hf2_eq : Sb2.card + (1 ::ₘ Sc2).card + 1 = p := by
    simp only [Multiset.card_cons]
    clear * - hp3 hq5 hBC_sum hSb_card hSc_card hSb_card_sum hSc_card_sum hkb_kc; omega
  have hw1_ge : 1 ≤ w₁ := by clear * - hd₁ hw₁ hw1_lo; omega
  have hv1_ge : 1 ≤ v₁ := by clear * - hd₁ hv₁ hv1_lo; omega
  have hwv1_ge : 3 ≤ w₁ + v₁ := by clear * - hd₁ hw₁ hv₁ hw1_lo hv1_lo hwv1_lo; omega
  have hw2_ge : 1 ≤ w₂ := by clear * - hd₁ hw₁ hw₂ hw1_hi hw3; omega
  have hv2_ge : 1 ≤ v₂ := by clear * - hd₁ hv₁ hv₂ hv1_hi hv3; omega
  have hwv2_ge : 3 ≤ w₂ + v₂ := by clear * - hd₁ hw₁ hw₂ hv₁ hv₂ hw1_hi hv1_hi hwv1_hi hw3 hv3; omega
  have hT1 : HasMultiTreeEdgeAt d₁ (w₁ ::ₘ 1 ::ₘ Sb1) (v₁ ::ₘ Sc1) w₁ v₁ := by
    apply universal_multiTree_edgeAt d₁ (by clear * - hq5 hf1_eq; omega) hw1_ge hv1_ge hwv1_ge
    · intro x hx; rcases Multiset.mem_cons.mp hx with rfl | h
      · exact Nat.one_pos
      · exact hpos_Sb1 x h
    · exact hpos_Sc1
    · simp only [Multiset.sum_cons, ← hsb_eq]; clear * - hd₁ hw₁ hw1_lo; omega
    · rw [← hsc_eq]; clear * - hd₁ hv₁ hv1_lo; omega
    · clear * - hd₁ hf1_eq; omega
    · exact Or.inl (Multiset.mem_cons_self 1 Sb1)
  have hT2 : HasMultiTreeEdgeAt d₂ (w₂ ::ₘ Sb2) (v₂ ::ₘ 1 ::ₘ Sc2) w₂ v₂ := by
    apply universal_multiTree_edgeAt d₂ (by clear * - hp3 hf2_eq; omega) hw2_ge hv2_ge hwv2_ge
    · exact hpos_Sb2
    · intro y hy; rcases Multiset.mem_cons.mp hy with rfl | h
      · exact Nat.one_pos
      · exact hpos_Sc2 y h
    · clear * - hd₁ hd₂ hw₁ hw₂ hw1_lo hw1_hi hw3 hs1_le hSB_id hSb_sum_sum; omega
    · simp only [Multiset.sum_cons]
      clear * - hd₁ hd₂ hv₁ hv₂ hv1_lo hv1_hi hv3 hs1_le hSC_id hSc_sum_sum; omega
    · clear * - hd₂ hf2_eq; omega
    · exact Or.inr (Multiset.mem_cons_self 1 Sc2)
  rcases glue_2edge_multiTree hT1 hT2 with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have hdim : d₁ + d₂ = d := by clear * - hd_eq hd₁ hd₂ hs1_le; omega
  have hfx' : fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 := by
    rw [hfx, hf1_eq, hf2_eq, show d₁ - q = s₁ by clear * - hd₁; omega,
      show d₂ - p = s - s₁ by clear * - hd₂; omega]
    calc (q ::ₘ Multiset.replicate s₁ 1) + (p ::ₘ Multiset.replicate (s - s₁) 1)
        = p ::ₘ q ::ₘ (Multiset.replicate s₁ 1 + Multiset.replicate (s - s₁) 1) := by
            rw [Multiset.cons_add, Multiset.add_cons, Multiset.cons_swap]
      _ = p ::ₘ q ::ₘ Multiset.replicate s 1 := by
            rw [← Multiset.replicate_add, show s₁ + (s - s₁) = s by clear * - hs1_le; omega]
  have hfy' : fullCycleType y = b := by
    rw [hfy, show w₁ + w₂ = w by clear * - hd₁ hw₁ hw₂ hw1_hi hw3; omega, hb_decomp, hSb_m,
      Multiset.cons_add]
  have hfz' : fullCycleType z = c := by
    rw [hfz, show v₁ + v₂ = v by clear * - hd₁ hv₁ hv₂ hv1_hi hv3; omega, hc_decomp, hSc_m,
      Multiset.add_cons]
  subst hdim
  exact ⟨x, y, z, hfx', hfy', hfz', hxyz, htr⟩

/-- Generalized Golden Crossing for sorted lists: `minSum L (k + 1) ≤ maxSum L k + L[0]`. -/
private lemma minSum_succ_le_maxSum_add_head {L : List ℕ} (hsort : L.Pairwise (· ≤ ·))
    {k : ℕ} (hk : k < L.length) :
    minSum L (k + 1) ≤ maxSum L k + L[0]'(by omega) := by
  cases L with
  | nil => simp at hk
  | cons a t =>
    simp only [minSum, maxSum, List.take_succ_cons, List.sum_cons, List.length_cons,
      List.getElem_cons_zero]
    have hts : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    have hle_t : (t.take k).sum ≤ (t.drop (t.length - k)).sum :=
      minSum_le_maxSum hts (by simp at hk; omega)
    have hsub : t.length + 1 - k = (t.length - k) + 1 := by simp at hk; omega
    rw [hsub, List.drop_succ_cons]
    omega

/-- Lower bound for `maxSum` of a list with all entries `≥ m`: `k * m ≤ maxSum L k`. -/
private lemma maxSum_ge_mul_min {L : List ℕ} {m : ℕ} (hm : ∀ x ∈ L, m ≤ x)
    {k : ℕ} (hk : k ≤ L.length) :
    k * m ≤ maxSum L k := by
  have hlen : (L.drop (L.length - k)).length = k := by simp; omega
  have h1 := list_length_mul_le_sum (L := L.drop (L.length - k)) (a := m)
    (fun x hx => hm x (List.mem_of_mem_drop hx))
  rw [hlen] at h1
  exact h1

/-- Generalized `nojump_12_asym` valid for all `3 ≤ p ≤ q`, `5 ≤ q` when `Lc[0] ≤ 2`. -/
private lemma nojump_12_asym_p3 {p q s w v B C S_B S_C k j Mb Mc : ℕ}
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hBC : B + C = p + q - 4) (hkj : k + j = q - 3)
    (hkB : k < B) (hjC : j < C)
    (hSB : S_B + w + 1 = p + q + s)
    (hSC : S_C + v + 1 = p + q + s)
    (hMb_mean : k * S_B ≤ B * Mb)
    (hTMc : j * (S_C - 2) ≤ (C - 1) * Mc)
    (hMc : Mc + v ≤ q) (hMb : Mb + w ≤ q + 1) : False := by
  by_cases hp5 : 5 ≤ p
  · exact nojump_12_asym hp5 hpq hs2 hw3 hv3 hBC hkj hkB hjC hSB hSC hMb_mean hTMc hMc hMb
  · have h1 : (k : ℤ) * (p : ℤ) ≤ ((B - k : ℕ) : ℤ) * ((q : ℤ) - 2) := by
      have h1a : (k : ℤ) * (S_B : ℤ) ≤ (B : ℤ) * (Mb : ℤ) := by
        have := Nat.cast_le (α := ℤ).mpr hMb_mean; push_cast at this; exact this
      have hBsplit : (B : ℤ) = (k : ℤ) + ((B - k : ℕ) : ℤ) := by omega
      have hdiff : (p : ℤ) ≤ (S_B : ℤ) - (Mb : ℤ) := by omega
      have hMb_le : (Mb : ℤ) ≤ (q : ℤ) - 2 := by omega
      have hk0 : (0 : ℤ) ≤ k := by omega
      have hx0 : (0 : ℤ) ≤ ((B - k : ℕ) : ℤ) := by omega
      nlinarith only [h1a, hBsplit, hdiff, hMb_le, hk0, hx0]
    have h2 : (j : ℤ) * ((p : ℤ) - 1) ≤ ((C - 1 - j : ℕ) : ℤ) * ((q : ℤ) - 3) := by
      have h2a : (j : ℤ) * ((S_C : ℤ) - 2) ≤ ((C - 1 : ℕ) : ℤ) * (Mc : ℤ) := by
        have hcast : ((j * (S_C - 2) : ℕ) : ℤ) ≤ (((C - 1) * Mc : ℕ) : ℤ) := Nat.cast_le.mpr hTMc
        push_cast at hcast
        have hsub : ((S_C - 2 : ℕ) : ℤ) = (S_C : ℤ) - 2 := by omega
        rwa [hsub] at hcast
      have hCsplit : ((C - 1 : ℕ) : ℤ) = (j : ℤ) + ((C - 1 - j : ℕ) : ℤ) := by omega
      have hdiff : (p : ℤ) - 1 ≤ (S_C : ℤ) - 2 - (Mc : ℤ) := by omega
      have hMc_le : (Mc : ℤ) ≤ (q : ℤ) - 3 := by omega
      have hj0 : (0 : ℤ) ≤ j := by omega
      have hy0 : (0 : ℤ) ≤ ((C - 1 - j : ℕ) : ℤ) := by omega
      nlinarith only [h2a, hCsplit, hdiff, hMc_le, hj0, hy0]
    have hsum_kj : (k : ℤ) + (j : ℤ) = (q : ℤ) - 3 := by omega
    have hsum_xy : ((B - k : ℕ) : ℤ) + ((C - 1 - j : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
    have hle_ky : (q : ℤ) + (k : ℤ) + ((C - 1 - j : ℕ) : ℤ) ≤ (p : ℤ) + 1 := by
      nlinarith only [h1, h2, hsum_kj, hsum_xy]
    have hky : q + k + (C - 1 - j) ≤ p + 1 := by omega
    by_cases hp3_eq : p = 3
    · omega
    · have hp4 : p = 4 := by omega
      have hq5_eq : q = 5 := by omega
      have hk0 : k = 0 := by omega
      have hy0 : ((C - 1 - j : ℕ) : ℤ) = 0 := by omega
      have hj2 : (j : ℤ) = 2 := by omega
      have hpz : (p : ℤ) = 4 := by omega
      nlinarith only [h2, hy0, hj2, hpz]

/-- Endpoint check `P₁' hi' ∧ P₂' hi' ∧ P₃' hi'` for `dual_helly_2edge_p3`. -/
private lemma dual_helly_P_hi {p q s w v B C S_B S_C : ℕ} {Lb Lc : List ℕ}
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hB_eq : B = Lb.length) (hC_eq : C = Lc.length)
    (hSB_eq : S_B = Lb.sum) (hSC_eq : S_C = Lc.sum)
    (hBC_sum : B + C = p + q - 4)
    (hSB_id : S_B + w + 1 = p + q + s) (hSC_id : S_C + v + 1 = p + q + s) :
    let K := q - 2
    let hi' := min C K
    q ≤ maxSum Lc hi' + 1 + v - 2 ∧
    minSum Lb (K - hi') + 2 ≤ q + s ∧
    minSum Lb (K - hi') + 2 ≤ maxSum Lc hi' + 1 + v := by
  intro K hi'
  refine ⟨?_, ?_, ?_⟩
  · by_cases hCK : C ≤ K
    · have h1 : hi' = C := Nat.min_eq_left hCK
      rw [h1, hC_eq, maxSum, Nat.sub_self, List.drop_zero, ← hSC_eq]
      clear * - hp3 hq5 hs2 hv3 hSC_id; omega
    · have h1 : hi' = K := Nat.min_eq_right (by omega)
      rw [h1]
      have hge := maxSum_ge_k hLc_pos (k := K) (by clear * - hC_eq hCK; omega)
      clear * - hq5 hv3 hge; omega
  · by_cases hCK : C ≤ K
    · have h1 : hi' = C := Nat.min_eq_left hCK
      rw [h1]
      have hcompl := minSum_add_maxSum_compl Lb (k := K - C)
        (by clear * - hB_eq hp3 hq5 hBC_sum hCK; omega)
      rw [← hB_eq, ← hSB_eq] at hcompl
      have hrem : B - (K - C) = p - 2 := by clear * - hp3 hq5 hBC_sum hCK; omega
      rw [hrem] at hcompl
      have hge := maxSum_ge_k hLb_pos (k := p - 2)
        (by clear * - hB_eq hp3 hq5 hBC_sum hCK; omega)
      clear * - hp3 hw3 hSB_id hcompl hge; omega
    · have h1 : hi' = K := Nat.min_eq_right (by omega)
      rw [h1, Nat.sub_self, minSum, List.take_zero, List.sum_nil]
      clear * - hq5 hs2; omega
  · by_cases hCK : C ≤ K
    · have h1 : hi' = C := Nat.min_eq_left hCK
      rw [h1]
      have hMc : maxSum Lc C = S_C := by
        rw [hC_eq, maxSum, Nat.sub_self, List.drop_zero, ← hSC_eq]
      have hcompl := minSum_add_maxSum_compl Lb (k := K - C)
        (by clear * - hB_eq hp3 hq5 hBC_sum hCK; omega)
      rw [← hB_eq, ← hSB_eq] at hcompl
      have hrem : B - (K - C) = p - 2 := by clear * - hp3 hq5 hBC_sum hCK; omega
      rw [hrem] at hcompl
      have hge := maxSum_ge_k hLb_pos (k := p - 2)
        (by clear * - hB_eq hp3 hq5 hBC_sum hCK; omega)
      rw [hMc]; clear * - hp3 hw3 hv3 hSB_id hSC_id hcompl hge; omega
    · have h1 : hi' = K := Nat.min_eq_right (by omega)
      rw [h1, Nat.sub_self, minSum, List.take_zero, List.sum_nil]
      clear * - hv3; omega

/-- Endpoint check `Q₁' lo' ∧ Q₂' lo' ∧ Q₃' lo'` for `dual_helly_2edge_p3`. -/
private lemma dual_helly_Q_lo {p q s w v B C S_B S_C : ℕ} {Lb Lc : List ℕ}
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hB_eq : B = Lb.length) (hC_eq : C = Lc.length)
    (hSB_eq : S_B = Lb.sum) (hSC_eq : S_C = Lc.sum)
    (hBC_sum : B + C = p + q - 4)
    (hSB_id : S_B + w + 1 = p + q + s) (hSC_id : S_C + v + 1 = p + q + s)
    (hSB_w3 : w = 3 → B < S_B) (hSC_v3 : v = 3 → C < S_C) :
    let K := q - 2
    let lo' := K - B
    minSum Lc lo' + 3 ≤ q + s ∧
    q ≤ maxSum Lb (K - lo') + w - 2 ∧
    minSum Lc lo' + 3 ≤ maxSum Lb (K - lo') + w := by
  intro K lo'
  refine ⟨?_, ?_, ?_⟩
  · by_cases hBK : B ≤ K
    · have hcompl := minSum_add_maxSum_compl Lc (k := K - B)
        (by clear * - hC_eq hp3 hq5 hBC_sum hBK; omega)
      rw [← hC_eq, ← hSC_eq] at hcompl
      have hrem : C - (K - B) = p - 2 := by clear * - hp3 hq5 hBC_sum hBK; omega
      rw [hrem] at hcompl
      have hge := maxSum_ge_k hLc_pos (k := p - 2)
        (by clear * - hC_eq hp3 hq5 hBC_sum hBK; omega)
      by_cases hv4 : 4 ≤ v
      · dsimp only [lo']; clear * - hp3 hv4 hSC_id hcompl hge; omega
      · have hv_eq3 : v = 3 := by clear * - hv3 hv4; omega
        have hge1 := maxSum_ge_add_one hLc_sort hLc_pos
          (by rw [← hC_eq, ← hSC_eq]; exact hSC_v3 hv_eq3) (k := p - 2)
          (by clear * - hp3; omega) (by clear * - hC_eq hp3 hq5 hBC_sum hBK; omega)
        dsimp only [lo']; clear * - hp3 hv_eq3 hSC_id hcompl hge1; omega
    · rw [show lo' = 0 by clear * - hBK; omega, minSum, List.take_zero, List.sum_nil]
      clear * - hq5 hs2; omega
  · by_cases hBK : B ≤ K
    · rw [show K - lo' = B by clear * - hBK; omega, hB_eq, maxSum, Nat.sub_self,
        List.drop_zero, ← hSB_eq]
      clear * - hp3 hq5 hs2 hw3 hSB_id; omega
    · rw [show K - lo' = K by clear * - hBK; omega]
      have hge := maxSum_ge_k hLb_pos (k := K) (by clear * - hB_eq hBK; omega)
      by_cases hw4 : 4 ≤ w
      · clear * - hq5 hw4 hge; omega
      · have hw_eq3 : w = 3 := by clear * - hw3 hw4; omega
        have hge1 := maxSum_ge_add_one hLb_sort hLb_pos
          (by rw [← hB_eq, ← hSB_eq]; exact hSB_w3 hw_eq3) (k := K)
          (by clear * - hq5; omega) (by clear * - hB_eq hBK; omega)
        clear * - hq5 hw_eq3 hge1; omega
  · by_cases hBK : B ≤ K
    · have hMb : maxSum Lb (K - lo') = S_B := by
        rw [show K - lo' = B by clear * - hBK; omega, hB_eq, maxSum, Nat.sub_self,
          List.drop_zero, ← hSB_eq]
      have hcompl := minSum_add_maxSum_compl Lc (k := K - B)
        (by clear * - hC_eq hp3 hq5 hBC_sum hBK; omega)
      rw [← hC_eq, ← hSC_eq] at hcompl
      have hrem : C - (K - B) = p - 2 := by clear * - hp3 hq5 hBC_sum hBK; omega
      rw [hrem] at hcompl
      have hge := maxSum_ge_k hLc_pos (k := p - 2)
        (by clear * - hC_eq hp3 hq5 hBC_sum hBK; omega)
      rw [hMb]; dsimp only [lo']; clear * - hp3 hw3 hv3 hSB_id hSC_id hcompl hge; omega
    · rw [show lo' = 0 by clear * - hBK; omega, minSum, List.take_zero, List.sum_nil]
      clear * - hw3; omega

/-- Helper for `dual_helly_2edge_p3`: rules out simultaneous `¬ P₁' j ∧ ¬ Q₂' (j + 1)`. -/
private lemma dual_helly_h12 {p q s w v B C S_B S_C k j : ℕ} {Lb Lc : List ℕ}
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hB_eq : B = Lb.length) (hC_eq : C = Lc.length)
    (hSB_eq : S_B = Lb.sum) (hSC_eq : S_C = Lc.sum)
    (hB2 : 2 ≤ B) (hC2 : 2 ≤ C)
    (hhead : Lc[0]'(by omega) ≤ 2 ∨
      (3 ≤ Lb[0]'(by omega) ∧ 3 ≤ Lc[0]'(by omega) ∧
        Lb[0]'(by omega) + Lc[0]'(by omega) ≤ w + v - 1))
    (hBC_sum : B + C = p + q - 4) (hkj : k + j = q - 3) (hkB : k < B) (hjC : j < C)
    (hSB_id : S_B + w + 1 = p + q + s) (hSC_id : S_C + v + 1 = p + q + s) :
    ¬ (¬ (q ≤ maxSum Lc j + 1 + v - 2) ∧ ¬ (q ≤ maxSum Lb k + w - 2)) := by
  rintro ⟨hP1', hQ2'⟩
  rcases hhead with hLc2 | ⟨hLb3, hLc3, _⟩
  · have hMb_mean : k * S_B ≤ B * maxSum Lb k := by
      have := mul_maxSum_ge hLb_sort (show k ≤ Lb.length by clear * - hB_eq hkB; omega)
      rwa [← hB_eq, ← hSB_eq] at this
    have hTMc : j * (S_C - 2) ≤ (C - 1) * maxSum Lc j := by
      have := tail_mul_maxSum_ge_le2 hLc_sort (show j < Lc.length by clear * - hC_eq hjC; omega) hLc2
      rwa [← hC_eq, ← hSC_eq] at this
    exact nojump_12_asym_p3 hp3 hq5 hpq hs2 hw3 hv3 hBC_sum hkj hkB hjC hSB_id hSC_id
      hMb_mean hTMc (by clear * - hq5 hv3 hP1'; omega) (by clear * - hq5 hw3 hQ2'; omega)
  · have hLb_all3 : ∀ x ∈ Lb, 3 ≤ x := fun x hx => by
      rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
      cases i with
      | zero => exact hLb3
      | succ m =>
        have hrel := List.pairwise_iff_getElem.mp hLb_sort 0 (m + 1)
          (by clear * - hB_eq hB2; omega) hi (Nat.zero_lt_succ m)
        clear * - hLb3 hrel; omega
    have hLc_all3 : ∀ y ∈ Lc, 3 ≤ y := fun y hy => by
      rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
      cases i with
      | zero => exact hLc3
      | succ m =>
        have hrel := List.pairwise_iff_getElem.mp hLc_sort 0 (m + 1)
          (by clear * - hC_eq hC2; omega) hi (Nat.zero_lt_succ m)
        clear * - hLc3 hrel; omega
    have hMb3 : k * 3 ≤ maxSum Lb k := maxSum_ge_mul_min hLb_all3 (by clear * - hB_eq hkB; omega)
    have hMc3 : j * 3 ≤ maxSum Lc j := maxSum_ge_mul_min hLc_all3 (by clear * - hC_eq hjC; omega)
    clear * - hq5 hw3 hv3 hkj hP1' hQ2' hMb3 hMc3; omega

/-- Helper for `dual_helly_2edge_p3`: handles the `¬ P₂' j ∧ ¬ Q₁' (j + 1)` branch
    (contradiction for `5 ≤ p`; explicit `kb = B - 1` witness for `p = 3` and `p = 4`). -/
private lemma dual_helly_21_hit {p q s w v B C S_B S_C k j : ℕ} {Lb Lc : List ℕ}
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (hpq : p ≤ q) (hs2 : 2 ≤ s)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hB_eq : B = Lb.length) (hC_eq : C = Lc.length)
    (hSB_eq : S_B = Lb.sum) (hSC_eq : S_C = Lc.sum)
    (hB2 : 2 ≤ B) (hC2 : 2 ≤ C)
    (hLb0_le : Lb[0]'(by omega) ≤ w)
    (hBC_sum : B + C = p + q - 4) (hkj : k + j = q - 3) (hkB : k < B) (hjC : j < C)
    (hSB_id : S_B + w + 1 = p + q + s) (hSC_id : S_C + v + 1 = p + q + s)
    (hSB_w3 : w = 3 → B < S_B) (hSC_v3 : v = 3 → C < S_C)
    (hP2' : ¬ (minSum Lb (k + 1) + 2 ≤ q + s))
    (hQ1' : ¬ (minSum Lc (j + 1) + 3 ≤ q + s)) :
    ∃ kb : ℕ, (q - 2) - C ≤ kb ∧ kb ≤ min B (q - 2) ∧
      q ≤ maxSum Lb kb + 1 + w - 2 ∧
      minSum Lc ((q - 2) - kb) + 2 ≤ q + s ∧
      minSum Lc ((q - 2) - kb) + 2 ≤ maxSum Lb kb + 1 + w ∧
      minSum Lb kb + 3 ≤ q + s ∧
      q ≤ maxSum Lc ((q - 2) - kb) + v - 2 ∧
      minSum Lb kb + 3 ≤ maxSum Lc ((q - 2) - kb) + v := by
  have hwb := minSum_upper_weak hLb_sort hLb_pos (show k + 1 ≤ Lb.length by clear * - hB_eq hkB; omega)
  have hwc := minSum_upper_weak hLc_sort hLc_pos (show j + 1 ≤ Lc.length by clear * - hC_eq hjC; omega)
  rw [← hB_eq, ← hSB_eq] at hwb
  rw [← hC_eq, ← hSC_eq] at hwc
  by_cases hp5 : 5 ≤ p
  · exfalso
    refine nojump_21_b1 hp5 hpq hs2 hv3 hw3 (by clear * - hwv7; omega)
      (by clear * - hBC_sum; omega) (by clear * - hkj; omega) hjC hkB hSC_id hSB_id
      hwc hwb (fun hlt => ?_) (fun hlt => ?_)
      (by clear * - hQ1'; omega) (by clear * - hP2'; omega)
    · have := minSum_upper_dichotomy_ge1 hLc_sort hLc_pos (Nat.succ_pos j)
        (show j + 1 < Lc.length by clear * - hC_eq hlt; omega)
      rwa [← hC_eq, ← hSC_eq] at this
    · have := minSum_upper_dichotomy_ge1 hLb_sort hLb_pos (Nat.succ_pos k)
        (show k + 1 < Lb.length by clear * - hB_eq hlt; omega)
      rwa [← hB_eq, ← hSB_eq] at this
  · have hb_tail : minSum Lb (k + 1) + 2 * (B - (k + 1)) ≤ S_B := by
      rcases hwb with h1 | h2
      · clear * - hq5 hkj hs2 hP2' h1; omega
      · exact h2
    have hc_tail : minSum Lc (j + 1) + 2 * (C - (j + 1)) ≤ S_C := by
      rcases hwc with h1 | h2
      · clear * - hq5 hkj hs2 hQ1' h1; omega
      · exact h2
    have hB_gap : 2 * (B - (k + 1)) + w ≤ p := by clear * - hb_tail hSB_id hP2'; omega
    have hC_gap : 2 * (C - (j + 1)) + v ≤ p + 1 := by clear * - hc_tail hSC_id hQ1'; omega
    have hsum_rem : (B - (k + 1)) + (C - (j + 1)) = p - 3 := by
      clear * - hBC_sum hkj hkB hjC hp3 hq5; omega
    have hBk : B = k + 1 := by clear * - hp5 hw3 hB_gap hkB; omega
    have hLb_last : maxSum Lb 1 = S_B - minSum Lb (B - 1) := by
      have h1 := minSum_add_maxSum_compl Lb (k := B - 1) (by clear * - hB_eq hB2; omega)
      rw [← hB_eq, ← hSB_eq, show B - (B - 1) = 1 by clear * - hB2; omega] at h1
      clear * - h1; omega
    have hMb_Bm1 : maxSum Lb (B - 1) = S_B - Lb[0]'(by clear * - hB_eq hB2; omega) := by
      have h1 := minSum_add_maxSum_compl Lb (k := 1) (by clear * - hB_eq hB2; omega)
      rw [← hB_eq, ← hSB_eq] at h1
      have hm1 : minSum Lb 1 = Lb[0]'(by clear * - hB_eq hB2; omega) := by
        cases Lb with
        | nil => simp at hB_eq; clear * - hB_eq hB2; omega
        | cons a t => simp [minSum]
      rw [hm1] at h1; clear * - h1; omega
    by_cases hp3_eq : p = 3
    · have hw3_eq : w = 3 := by clear * - hp3_eq hw3 hB_gap hBk; omega
      have hCj : C = j + 1 := by clear * - hp3_eq hsum_rem hBk hjC; omega
      have hv4_eq : v = 4 := by clear * - hp3_eq hw3_eq hwv7 hC_gap hCj; omega
      have hK_Bm1 : (q - 2) - (B - 1) = C := by clear * - hBk hCj hkj hq5; omega
      have hLb_last2 : 2 ≤ maxSum Lb 1 := by
        have h1 := maxSum_ge_add_one hLb_sort hLb_pos
          (by rw [← hB_eq, ← hSB_eq]; exact hSB_w3 hw3_eq) (k := 1) le_rfl
          (by clear * - hB_eq hB2; omega)
        clear * - h1; omega
      have hMc_C : maxSum Lc C = S_C := by
        rw [hC_eq, maxSum, Nat.sub_self, List.drop_zero, ← hSC_eq]
      have hmc_C : minSum Lc C = S_C := by
        rw [hC_eq, minSum, List.take_length, ← hSC_eq]
      refine ⟨B - 1, by clear * - hK_Bm1 hBk hCj hkj hq5; omega,
        by clear * - hBk hkj hq5; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hMb_Bm1]; clear * - hp3_eq hw3_eq hs2 hSB_id hLb0_le; omega
      · rw [hK_Bm1, hmc_C]; clear * - hp3_eq hv4_eq hSC_id; omega
      · rw [hK_Bm1, hmc_C, hMb_Bm1]; clear * - hp3_eq hw3_eq hv4_eq hSB_id hSC_id hLb0_le; omega
      · clear * - hp3_eq hw3_eq hSB_id hLb_last hLb_last2; omega
      · rw [hK_Bm1, hMc_C]; clear * - hp3_eq hv4_eq hs2 hSC_id; omega
      · rw [hK_Bm1, hMc_C]; clear * - hp3_eq hw3_eq hv4_eq hSB_id hSC_id hLb_last hLb_last2; omega
    · have hp4_eq : p = 4 := by clear * - hp3 hp5 hp3_eq; omega
      have hCj : C = j + 2 := by clear * - hp4_eq hsum_rem hBk hjC; omega
      have hv3_eq : v = 3 := by clear * - hp4_eq hv3 hC_gap hCj; omega
      have hw4_eq : w = 4 := by clear * - hp4_eq hv3_eq hwv7 hB_gap hBk; omega
      have hK_Bm1 : (q - 2) - (B - 1) = C - 1 := by clear * - hBk hCj hkj hq5; omega
      have hLc_last_le2 : maxSum Lc 1 ≤ 2 := by
        have h1 := minSum_add_maxSum_compl Lc (k := C - 1) (by clear * - hC_eq hC2; omega)
        rw [← hC_eq, ← hSC_eq, show C - (C - 1) = 1 by clear * - hC2; omega] at h1
        have hj1 : j + 1 = C - 1 := by clear * - hCj; omega
        rw [hj1] at hQ1'
        clear * - h1 hQ1' hSC_id hp4_eq hv3_eq; omega
      have hLc_last_ge2 : 2 ≤ maxSum Lc 1 := by
        have h1 := maxSum_ge_add_one hLc_sort hLc_pos
          (by rw [← hC_eq, ← hSC_eq]; exact hSC_v3 hv3_eq) (k := 1) le_rfl
          (by clear * - hC_eq hC2; omega)
        clear * - h1; omega
      have hmc_Cm1 : minSum Lc (C - 1) = S_C - 2 := by
        have h1 := minSum_add_maxSum_compl Lc (k := C - 1) (by clear * - hC_eq hC2; omega)
        rw [← hC_eq, ← hSC_eq, show C - (C - 1) = 1 by clear * - hC2; omega] at h1
        clear * - h1 hLc_last_le2 hLc_last_ge2; omega
      have hm1_c : minSum Lc 1 = Lc[0]'(by clear * - hC_eq hC2; omega) := by
        cases Lc with
        | nil => simp at hC_eq; clear * - hC_eq hC2; omega
        | cons a t => simp [minSum]
      have hMc_Cm1 : maxSum Lc (C - 1) = S_C - Lc[0]'(by clear * - hC_eq hC2; omega) := by
        have h1 := minSum_add_maxSum_compl Lc (k := 1) (by clear * - hC_eq hC2; omega)
        rw [← hC_eq, ← hSC_eq, hm1_c] at h1; clear * - h1; omega
      have hLc0_le2 : Lc[0]'(by clear * - hC_eq hC2; omega) ≤ 2 := by
        have h1 := minSum_le_maxSum hLc_sort (k := 1) (by clear * - hC_eq hC2; omega)
        clear * - h1 hm1_c hLc_last_le2; omega
      have hSB_gt_B : B < S_B := by clear * - hSB_id hp4_eq hw4_eq hBk hkj hs2 hq5; omega
      have hLb_last2 : 2 ≤ maxSum Lb 1 := by
        have h1 := maxSum_ge_add_one hLb_sort hLb_pos
          (by rw [← hB_eq, ← hSB_eq]; exact hSB_gt_B) (k := 1) le_rfl
          (by clear * - hB_eq hB2; omega)
        clear * - h1; omega
      refine ⟨B - 1, by clear * - hK_Bm1 hBk hCj hkj hq5; omega,
        by clear * - hBk hkj hq5; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hMb_Bm1]; clear * - hp4_eq hw4_eq hs2 hSB_id hLb0_le; omega
      · rw [hK_Bm1, hmc_Cm1]; clear * - hp4_eq hv3_eq hq5 hSC_id; omega
      · rw [hK_Bm1, hmc_Cm1, hMb_Bm1]; clear * - hp4_eq hw4_eq hv3_eq hSB_id hSC_id hLb0_le; omega
      · clear * - hp4_eq hw4_eq hSB_id hLb_last hLb_last2; omega
      · rw [hK_Bm1, hMc_Cm1]; clear * - hp4_eq hv3_eq hs2 hSC_id hLc0_le2; omega
      · rw [hK_Bm1, hMc_Cm1]
        clear * - hp4_eq hw4_eq hv3_eq hSB_id hSC_id hLb_last hLb_last2 hLc0_le2; omega

/-- Pure-arithmetic fallback for `dual_helly_2edge_p3`: when both `(1, 2)` and `(2, 1)` jump
    pairs are ruled out, any remaining failure pair at `(j, k)` implies `kb = k` satisfies all 6
    target inequalities. -/
private lemma dual_helly_fallback {q s w v mb Mb mb1 mc1 Mc Mc1 lb0 lc0 : ℕ}
    (hs2 : 2 ≤ s) (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hlb0 : lb0 ≤ w) (hlc0 : lc0 ≤ v) (hsum_heads : lb0 + lc0 ≤ w + v - 1)
    (hGCb : mb1 ≤ Mb + lb0) (hGCc : mc1 ≤ Mc + lc0)
    (hMc_inc : Mc + 1 ≤ Mc1) (hmb_inc : mb + 1 ≤ mb1)
    (hmb_le : mb ≤ Mb) (hmc_le : mc1 ≤ Mc1)
    (h12' : ¬ (¬ (q ≤ Mc + 1 + v - 2) ∧ ¬ (q ≤ Mb + w - 2)))
    (h21' : ¬ (¬ (mb1 + 2 ≤ q + s) ∧ ¬ (mc1 + 3 ≤ q + s)))
    (hjump : ¬ ((¬ (q ≤ Mc + 1 + v - 2) → mc1 + 3 ≤ q + s ∧ q ≤ Mb + w - 2 ∧ mc1 + 3 ≤ Mb + w) ∧
                (¬ (mb1 + 2 ≤ q + s) → mc1 + 3 ≤ q + s ∧ q ≤ Mb + w - 2 ∧ mc1 + 3 ≤ Mb + w) ∧
                (¬ (mb1 + 2 ≤ Mc + 1 + v) → mc1 + 3 ≤ q + s ∧ q ≤ Mb + w - 2 ∧ mc1 + 3 ≤ Mb + w))) :
    q ≤ Mb + 1 + w - 2 ∧
    mc1 + 2 ≤ q + s ∧
    mc1 + 2 ≤ Mb + 1 + w ∧
    mb + 3 ≤ q + s ∧
    q ≤ Mc1 + v - 2 ∧
    mb + 3 ≤ Mc1 + v := by
  let P1 := q ≤ Mc + 1 + v - 2
  let P2 := mb1 + 2 ≤ q + s
  let P3 := mb1 + 2 ≤ Mc + 1 + v
  let Q1 := mc1 + 3 ≤ q + s
  let Q2 := q ≤ Mb + w - 2
  let Q3 := mc1 + 3 ≤ Mb + w
  have hpair : (¬ P1 ∧ ¬ Q1) ∨ (¬ P1 ∧ ¬ Q3) ∨ (¬ P2 ∧ ¬ Q2) ∨ (¬ P2 ∧ ¬ Q3) ∨
      (¬ P3 ∧ ¬ Q1) ∨ (¬ P3 ∧ ¬ Q2) ∨ (P1 ∧ Q1 ∧ ¬ P3 ∧ ¬ Q3) := by
    by_contra h
    apply hjump
    refine ⟨fun h1 => ⟨?_, ?_, ?_⟩, fun h2 => ⟨?_, ?_, ?_⟩, fun h3 => ⟨?_, ?_, ?_⟩⟩
    · by_contra hq1; exact h (Or.inl ⟨h1, hq1⟩)
    · by_contra hq2; exact h12' ⟨h1, hq2⟩
    · by_contra hq3; exact h (Or.inr (Or.inl ⟨h1, hq3⟩))
    · by_contra hq1; exact h21' ⟨h2, hq1⟩
    · by_contra hq2; exact h (Or.inr (Or.inr (Or.inl ⟨h2, hq2⟩)))
    · by_contra hq3; exact h (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, hq3⟩))))
    · by_contra hq1; exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hq1⟩)))))
    · by_contra hq2; exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hq2⟩))))))
    · by_contra hq3
      by_cases hp1 : P1
      · by_cases hq1 : Q1
        · exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hp1, hq1, h3, hq3⟩))))))
        · exact h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, hq1⟩)))))
      · exact h (Or.inr (Or.inl ⟨hp1, hq3⟩))
  rcases hpair with ⟨hP1, hQ1⟩ | ⟨hP1, hQ3⟩ | ⟨hP2, hQ2⟩ | ⟨hP2, hQ3⟩ |
      ⟨hP3, hQ1⟩ | ⟨hP3, hQ2⟩ | ⟨hP1, hQ1, hP3, hQ3⟩
  · have hQ2 : Q2 := by by_contra h; exact h12' ⟨hP1, h⟩
    have hP2 : P2 := by by_contra h; exact h21' ⟨h, hQ1⟩
    dsimp only [P1, P2, Q1, Q2] at hP1 hP2 hQ1 hQ2
    refine ⟨by clear * - hw3 hQ2; omega,
      by clear * - hs2 hv3 hlc0 hGCc hP1; omega,
      by clear * - hv3 hlc0 hGCc hP1 hQ2; omega,
      by clear * - hmb_inc hP2; omega,
      by clear * - hs2 hv3 hmc_le hQ1; omega,
      by clear * - hs2 hv3 hlc0 hGCc hmc_le hmb_inc hP1 hP2 hQ1; omega⟩
  · have hQ2 : Q2 := by by_contra h; exact h12' ⟨hP1, h⟩
    dsimp only [P1, Q2, Q3] at hP1 hQ2 hQ3
    refine ⟨by clear * - hw3 hQ2; omega,
      by clear * - hs2 hv3 hlc0 hGCc hP1; omega,
      by clear * - hv3 hlc0 hGCc hP1 hQ2; omega,
      by clear * - hs2 hw3 hv3 hlc0 hGCc hmb_le hP1 hQ3; omega,
      by clear * - hv3 hmc_le hQ2 hQ3; omega,
      by clear * - hw3 hv3 hlc0 hGCc hmc_le hmb_le hP1 hQ2 hQ3; omega⟩
  · have hP1 : P1 := by by_contra h; exact h12' ⟨h, hQ2⟩
    have hQ1 : Q1 := by by_contra h; exact h21' ⟨hP2, h⟩
    dsimp only [P1, P2, Q1, Q2] at hP1 hP2 hQ1 hQ2
    refine ⟨by clear * - hs2 hw3 hlb0 hGCb hP2; omega,
      by clear * - hQ1; omega,
      by clear * - hs2 hw3 hlb0 hGCb hP2 hQ1; omega,
      by clear * - hs2 hw3 hmb_le hQ2; omega,
      by clear * - hv3 hMc_inc hP1; omega,
      by clear * - hw3 hv3 hMc_inc hmb_le hP1 hQ2; omega⟩
  · have hQ1 : Q1 := by by_contra h; exact h21' ⟨hP2, h⟩
    dsimp only [P2, Q1, Q3] at hP2 hQ1 hQ3
    refine ⟨by clear * - hs2 hw3 hlb0 hGCb hP2; omega,
      by clear * - hQ1; omega,
      by clear * - hlb0 hGCb hP2 hQ1 hQ3; omega,
      by clear * - hw3 hmb_le hQ1 hQ3; omega,
      by clear * - hs2 hw3 hv3 hlb0 hGCb hmc_le hP2 hQ3; omega,
      by clear * - hwv7 hmc_le hmb_le hQ3; omega⟩
  · have hP2 : P2 := by by_contra h; exact h21' ⟨h, hQ1⟩
    dsimp only [P2, P3, Q1] at hP2 hP3 hQ1
    refine ⟨by clear * - hs2 hw3 hv3 hsum_heads hGCb hGCc hP2 hP3 hQ1; omega,
      by clear * - hlc0 hGCc hP2 hP3; omega,
      by clear * - hw3 hv3 hsum_heads hGCb hGCc hP3; omega,
      by clear * - hmb_inc hP2; omega,
      by clear * - hs2 hv3 hmc_le hQ1; omega,
      by clear * - hv3 hlc0 hGCc hmc_le hmb_inc hP2 hP3 hQ1; omega⟩
  · have hP1 : P1 := by by_contra h; exact h12' ⟨h, hQ2⟩
    dsimp only [P1, P3, Q2] at hP1 hP3 hQ2
    refine ⟨by clear * - hw3 hlb0 hGCb hP1 hP3; omega,
      by clear * - hs2 hw3 hv3 hsum_heads hGCb hGCc hP3 hQ2; omega,
      by clear * - hw3 hv3 hsum_heads hGCb hGCc hP3; omega,
      by clear * - hs2 hw3 hmb_le hQ2; omega,
      by clear * - hv3 hMc_inc hP1; omega,
      by clear * - hw3 hv3 hMc_inc hmb_le hP1 hQ2; omega⟩
  · dsimp only [P1, P3, Q1, Q3] at hP1 hP3 hQ1 hQ3
    refine ⟨by clear * - hw3 hv3 hlb0 hGCb hP1 hP3; omega,
      by clear * - hQ1; omega,
      by clear * - hw3 hv3 hsum_heads hGCb hGCc hP3; omega,
      by clear * - hw3 hmb_le hQ1 hQ3; omega,
      by clear * - hv3 hMc_inc hP1; omega,
      by clear * - hwv7 hmc_le hmb_le hQ3; omega⟩

/-- Generalized Dual-Orientation 3-Interval 1D Helly theorem for `3 ≤ p ≤ q`, `5 ≤ q`,
    `2 ≤ s`, `3 ≤ w`, `3 ≤ v`, `7 ≤ w + v`, requiring only `Lc[0] ≤ 2` OR
    (`3 ≤ Lb[0] ∧ 3 ≤ Lc[0] ∧ Lb[0] + Lc[0] ≤ w + v - 1`). -/
private lemma dual_helly_2edge_p3 {p q s w v B C S_B S_C : ℕ}
    {Lb Lc : List ℕ}
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (hpq : p ≤ q) (hs2 : 2 ≤ s)
    (hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hLb_sort : Lb.Pairwise (· ≤ ·)) (hLc_sort : Lc.Pairwise (· ≤ ·))
    (hLb_pos : ∀ x ∈ Lb, 1 ≤ x) (hLc_pos : ∀ y ∈ Lc, 1 ≤ y)
    (hLb_le : ∀ x ∈ Lb, x ≤ w) (hLc_le : ∀ y ∈ Lc, y ≤ v)
    (hB_eq : B = Lb.length) (hC_eq : C = Lc.length)
    (hSB_eq : S_B = Lb.sum) (hSC_eq : S_C = Lc.sum)
    (hB2 : 2 ≤ B) (hC2 : 2 ≤ C)
    (hhead : Lc[0]'(by omega) ≤ 2 ∨
      (3 ≤ Lb[0]'(by omega) ∧ 3 ≤ Lc[0]'(by omega) ∧
        Lb[0]'(by omega) + Lc[0]'(by omega) ≤ w + v - 1))
    (hBC_sum : B + C = p + q - 4)
    (hSB_id : S_B + w + 1 = p + q + s)
    (hSC_id : S_C + v + 1 = p + q + s)
    (hSB_w3 : w = 3 → B < S_B) (hSC_v3 : v = 3 → C < S_C) :
    (∃ jc : ℕ, (q - 2) - B ≤ jc ∧ jc ≤ min C (q - 2) ∧
      q ≤ maxSum Lc jc + 1 + v - 2 ∧
      minSum Lb ((q - 2) - jc) + 2 ≤ q + s ∧
      minSum Lb ((q - 2) - jc) + 2 ≤ maxSum Lc jc + 1 + v ∧
      minSum Lc jc + 3 ≤ q + s ∧
      q ≤ maxSum Lb ((q - 2) - jc) + w - 2 ∧
      minSum Lc jc + 3 ≤ maxSum Lb ((q - 2) - jc) + w) ∨
    (∃ kb : ℕ, (q - 2) - C ≤ kb ∧ kb ≤ min B (q - 2) ∧
      q ≤ maxSum Lb kb + 1 + w - 2 ∧
      minSum Lc ((q - 2) - kb) + 2 ≤ q + s ∧
      minSum Lc ((q - 2) - kb) + 2 ≤ maxSum Lb kb + 1 + w ∧
      minSum Lb kb + 3 ≤ q + s ∧
      q ≤ maxSum Lc ((q - 2) - kb) + v - 2 ∧
      minSum Lb kb + 3 ≤ maxSum Lc ((q - 2) - kb) + v) := by
  let K := q - 2
  let lo' := K - B
  let hi' := min C K
  have hlohi' : lo' ≤ hi' := by clear * - hp3 hq5 hBC_sum; simp only [lo', hi', K]; omega
  let P₁' : ℕ → Prop := fun j => q ≤ maxSum Lc j + 1 + v - 2
  let P₂' : ℕ → Prop := fun j => minSum Lb (K - j) + 2 ≤ q + s
  let P₃' : ℕ → Prop := fun j => minSum Lb (K - j) + 2 ≤ maxSum Lc j + 1 + v
  let Q₁' : ℕ → Prop := fun j => minSum Lc j + 3 ≤ q + s
  let Q₂' : ℕ → Prop := fun j => q ≤ maxSum Lb (K - j) + w - 2
  let Q₃' : ℕ → Prop := fun j => minSum Lc j + 3 ≤ maxSum Lb (K - j) + w
  by_cases hcb : ∃ j, lo' ≤ j ∧ j ≤ hi' ∧ P₁' j ∧ P₂' j ∧ P₃' j ∧ Q₁' j ∧ Q₂' j ∧ Q₃' j
  · exact Or.inl hcb
  · right
    have hP_hi' : P₁' hi' ∧ P₂' hi' ∧ P₃' hi' :=
      dual_helly_P_hi hp3 hq5 hs2 hw3 hv3 hLb_pos hLc_pos hB_eq hC_eq hSB_eq hSC_eq
        hBC_sum hSB_id hSC_id
    have hQ_lo' : Q₁' lo' ∧ Q₂' lo' ∧ Q₃' lo' :=
      dual_helly_Q_lo hp3 hq5 hs2 hw3 hv3 hLb_sort hLc_sort hLb_pos hLc_pos hB_eq hC_eq
        hSB_eq hSC_eq hBC_sum hSB_id hSC_id hSB_w3 hSC_v3
    have hex_jump : ∃ j, lo' ≤ j ∧ j < hi' ∧
        ¬ ((¬ P₁' j → Q₁' (j + 1) ∧ Q₂' (j + 1) ∧ Q₃' (j + 1)) ∧
           (¬ P₂' j → Q₁' (j + 1) ∧ Q₂' (j + 1) ∧ Q₃' (j + 1)) ∧
           (¬ P₃' j → Q₁' (j + 1) ∧ Q₂' (j + 1) ∧ Q₃' (j + 1))) := by
      by_contra hnone
      push Not at hnone
      exact hcb (helly_1d_3x3 hlohi' P₁' P₂' P₃' Q₁' Q₂' Q₃' hP_hi' hQ_lo' hnone)
    rcases hex_jump with ⟨j, hj_lo, hj_hi, hjump⟩
    have hjC : j < C := by clear * - hj_hi; simp only [hi'] at hj_hi; omega
    obtain ⟨k, hk_eq⟩ : ∃ n, n = K - (j + 1) := ⟨_, rfl⟩
    have hkB : k < B := by clear * - hj_lo hj_hi hk_eq; simp only [lo', hi', K] at hj_lo hj_hi; omega
    have hkj : k + j = q - 3 := by clear * - hq5 hj_hi hk_eq; simp only [hi', K] at hj_hi; omega
    have hKj : K - j = k + 1 := by clear * - hj_hi hk_eq; simp only [hi', K] at hj_hi; omega
    have hKjj : K - (j + 1) = k := hk_eq.symm
    have hKk : (q - 2) - k = j + 1 := by clear * - hq5 hkj; omega
    have hLb0_le : Lb[0]'(by clear * - hB_eq hB2; omega) ≤ w :=
      hLb_le _ (List.getElem_mem (by clear * - hB_eq hB2; omega))
    have hLc0_le : Lc[0]'(by clear * - hC_eq hC2; omega) ≤ v :=
      hLc_le _ (List.getElem_mem (by clear * - hC_eq hC2; omega))
    have h12' : ¬ (¬ P₁' j ∧ ¬ Q₂' (j + 1)) := by
      simp only [P₁', Q₂', hKjj]
      exact dual_helly_h12 hp3 hq5 hpq hs2 hw3 hv3 hLb_sort hLc_sort hB_eq hC_eq hSB_eq hSC_eq
        hB2 hC2 hhead hBC_sum hkj hkB hjC hSB_id hSC_id
    by_cases h21_hit : ¬ P₂' j ∧ ¬ Q₁' (j + 1)
    · rcases h21_hit with ⟨hP2', hQ1'⟩
      simp only [P₂', Q₁', hKj] at hP2' hQ1'
      exact dual_helly_21_hit hp3 hq5 hpq hs2 hw3 hv3 hwv7 hLb_sort hLc_sort hLb_pos hLc_pos
        hB_eq hC_eq hSB_eq hSC_eq hB2 hC2 hLb0_le hBC_sum hkj hkB hjC hSB_id hSC_id
        hSB_w3 hSC_v3 hP2' hQ1'
    · have hsum_heads : Lb[0]'(by clear * - hB_eq hB2; omega) +
          Lc[0]'(by clear * - hC_eq hC2; omega) ≤ w + v - 1 := by
        rcases hhead with hLc2 | ⟨_, _, hsum⟩
        · clear * - hv3 hLb0_le hLc2; omega
        · exact hsum
      have hGCb : minSum Lb (k + 1) ≤ maxSum Lb k + Lb[0]'(by clear * - hB_eq hB2; omega) :=
        minSum_succ_le_maxSum_add_head hLb_sort (by clear * - hB_eq hkB; omega)
      have hGCc : minSum Lc (j + 1) ≤ maxSum Lc j + Lc[0]'(by clear * - hC_eq hC2; omega) :=
        minSum_succ_le_maxSum_add_head hLc_sort (by clear * - hC_eq hjC; omega)
      have hMc_inc : maxSum Lc j + 1 ≤ maxSum Lc (j + 1) :=
        maxSum_succ_ge_add_one hLc_pos (by clear * - hC_eq hjC; omega)
      have hmb_inc : minSum Lb k + 1 ≤ minSum Lb (k + 1) := by
        have hklt : k < Lb.length := by clear * - hB_eq hkB; omega
        simp only [minSum, List.take_add_one, List.getElem?_eq_getElem hklt,
          Option.toList_some, List.sum_append, List.sum_singleton]
        have hpos := hLb_pos Lb[k] (List.getElem_mem hklt)
        clear * - hpos; omega
      have hmb_le : minSum Lb k ≤ maxSum Lb k :=
        minSum_le_maxSum hLb_sort (by clear * - hB_eq hkB; omega)
      have hmc_le : minSum Lc (j + 1) ≤ maxSum Lc (j + 1) :=
        minSum_le_maxSum hLc_sort (by clear * - hC_eq hjC; omega)
      simp only [P₁', P₂', P₃', Q₁', Q₂', Q₃', hKj, hKjj] at h12' h21_hit hjump
      have hres := dual_helly_fallback hs2 hw3 hv3 hwv7 hLb0_le hLc0_le hsum_heads
        hGCb hGCc hMc_inc hmb_inc hmb_le hmc_le h12' h21_hit hjump
      refine ⟨k, by clear * - hq5 hkj hjC; omega, by clear * - hq5 hkj hkB; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact hres.1
      · rw [hKk]; exact hres.2.1
      · rw [hKk]; exact hres.2.2.1
      · exact hres.2.2.2.1
      · rw [hKk]; exact hres.2.2.2.2.1
      · rw [hKk]; exact hres.2.2.2.2.2

/-- Regime 1 driver: proves realizability for all `3 ≤ p ≤ q`, `5 ≤ q`, `2 ≤ s`,
    `w = max b ≥ 3`, `v = max c ≥ 3`, `w + v ≥ 7`, `1 ∈ b`, `1 ∈ c`, `|b| ≥ 4`, `|c| ≥ 4`,
    `2 ≤ r(b)`, `2 ≤ r(c)`, whenever `¬ (b = replicate m w + {1} ∧ c = replicate n v + {1})`. -/
private lemma realizable_wv_ge7_not_alleq {d p q s w v : ℕ} {b c : Multiset ℕ}
    (hp3 : 3 ≤ p) (hq5 : 5 ≤ q) (hpq : p ≤ q) (hs2 : 2 ≤ s) (hd_eq : p + q + s = d)
    (hb : Branch d b) (hc : Branch d c)
    (hbc_card : b.card + c.card = p + q) (hb4 : 4 ≤ b.card) (hc4 : 4 ≤ c.card)
    (h1b : 1 ∈ b) (h1c : 1 ∈ c)
    (hw_mem : w ∈ b) (hw_max : ∀ x ∈ b, x ≤ w) (hw3 : 3 ≤ w)
    (hv_mem : v ∈ c) (hv_max : ∀ y ∈ c, y ≤ v) (hv3 : 3 ≤ v) (hwv7 : 7 ≤ w + v)
    (hbr2 : 2 ≤ (b.filter (2 ≤ ·)).card) (hcr2 : 2 ≤ (c.filter (2 ≤ ·)).card)
    (hnot_eq : (∃ x ∈ (b.erase w).erase 1, x < w) ∨ (∃ y ∈ (c.erase v).erase 1, y < v)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1b' : 1 ∈ b.erase w := (Multiset.mem_erase_of_ne (by omega)).mpr h1b
  have h1c' : 1 ∈ c.erase v := (Multiset.mem_erase_of_ne (by omega)).mpr h1c
  set bp_m := (b.erase w).erase 1
  set cp_m := (c.erase v).erase 1
  have hb_dec : b = w ::ₘ 1 ::ₘ bp_m := by
    rw [Multiset.cons_erase h1b', Multiset.cons_erase hw_mem]
  have hc_dec : c = v ::ₘ 1 ::ₘ cp_m := by
    rw [Multiset.cons_erase h1c', Multiset.cons_erase hv_mem]
  set Lb := bp_m.sort (· ≤ ·)
  set Lc := cp_m.sort (· ≤ ·)
  have hLb_coe : (Lb : Multiset ℕ) = bp_m := bp_m.sort_eq (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = cp_m := cp_m.sort_eq (· ≤ ·)
  have hLb_sort : Lb.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hLc_sort : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hLb_pos : ∀ x ∈ Lb, 1 ≤ x := fun x hx => by
    have hx' : x ∈ b := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (hLb_coe ▸ Multiset.mem_coe.mpr hx))
    have := hb.1 x hx'; omega
  have hLc_pos : ∀ y ∈ Lc, 1 ≤ y := fun y hy => by
    have hy' : y ∈ c := Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (hLc_coe ▸ Multiset.mem_coe.mpr hy))
    have := hc.1 y hy'; omega
  have hLb_le : ∀ x ∈ Lb, x ≤ w := fun x hx =>
    hw_max x (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (hLb_coe ▸ Multiset.mem_coe.mpr hx)))
  have hLc_le : ∀ y ∈ Lc, y ≤ v := fun y hy =>
    hv_max y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase (hLc_coe ▸ Multiset.mem_coe.mpr hy)))
  have hB_card : Lb.length + 2 = b.card := by
    have h1 := congrArg Multiset.card hb_dec
    rw [← hLb_coe, Multiset.card_cons, Multiset.card_cons, Multiset.coe_card] at h1; omega
  have hC_card : Lc.length + 2 = c.card := by
    have h1 := congrArg Multiset.card hc_dec
    rw [← hLc_coe, Multiset.card_cons, Multiset.card_cons, Multiset.coe_card] at h1; omega
  have hSB_id : Lb.sum + w + 1 = p + q + s := by
    have h1 := congrArg Multiset.sum hb_dec
    rw [hb.2.1, ← hLb_coe, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_coe] at h1; omega
  have hSC_id : Lc.sum + v + 1 = p + q + s := by
    have h1 := congrArg Multiset.sum hc_dec
    rw [hc.2.1, ← hLc_coe, Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_coe] at h1; omega
  have hB2 : 2 ≤ Lb.length := by omega
  have hC2 : 2 ≤ Lc.length := by omega
  have hSB_w3 : w = 3 → Lb.length < Lb.sum := fun _ => by
    have hfil : (b.filter (2 ≤ ·)).card = 1 + (bp_m.filter (2 ≤ ·)).card := by
      rw [hb_dec, Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_neg _ (by omega),
        Multiset.card_cons]; omega
    have hbp_ge2 : (bp_m.filter (2 ≤ ·)) ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hfil; omega
    rcases Multiset.exists_mem_of_ne_zero hbp_ge2 with ⟨x, hx⟩
    have hx_mem : x ∈ Lb := Multiset.mem_coe.mp (hLb_coe.symm ▸ (Multiset.mem_filter.mp hx).1)
    have hx2 : 2 ≤ x := (Multiset.mem_filter.mp hx).2
    rcases List.append_of_mem hx_mem with ⟨l1, l2, hl⟩
    have h1 := list_length_mul_le_sum (L := l1) (a := 1) (fun z hz => hLb_pos z (by rw [hl]; simp [hz]))
    have h2 := list_length_mul_le_sum (L := l2) (a := 1) (fun z hz => hLb_pos z (by rw [hl]; simp [hz]))
    rw [hl]; simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons]; omega
  have hSC_v3 : v = 3 → Lc.length < Lc.sum := fun _ => by
    have hfil : (c.filter (2 ≤ ·)).card = 1 + (cp_m.filter (2 ≤ ·)).card := by
      rw [hc_dec, Multiset.filter_cons_of_pos _ (by omega), Multiset.filter_cons_of_neg _ (by omega),
        Multiset.card_cons]; omega
    have hcp_ge2 : (cp_m.filter (2 ≤ ·)) ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hfil; omega
    rcases Multiset.exists_mem_of_ne_zero hcp_ge2 with ⟨y, hy⟩
    have hy_mem : y ∈ Lc := Multiset.mem_coe.mp (hLc_coe.symm ▸ (Multiset.mem_filter.mp hy).1)
    have hy2 : 2 ≤ y := (Multiset.mem_filter.mp hy).2
    rcases List.append_of_mem hy_mem with ⟨l1, l2, hl⟩
    have h1 := list_length_mul_le_sum (L := l1) (a := 1) (fun z hz => hLc_pos z (by rw [hl]; simp [hz]))
    have h2 := list_length_mul_le_sum (L := l2) (a := 1) (fun z hz => hLc_pos z (by rw [hl]; simp [hz]))
    rw [hl]; simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons]; omega
  have hLb0_lt : (∃ x ∈ bp_m, x < w) → Lb[0]'(by omega) < w := by
    rintro ⟨x, hx, hxw⟩
    have hxL : x ∈ Lb := Multiset.mem_coe.mp (hLb_coe.symm ▸ hx)
    rcases List.getElem_of_mem hxL with ⟨i, hi, rfl⟩
    cases i with
    | zero => exact hxw
    | succ m =>
      have hrel := List.pairwise_iff_getElem.mp hLb_sort 0 (m + 1) (by omega) hi (by omega)
      omega
  have hLc0_lt : (∃ y ∈ cp_m, y < v) → Lc[0]'(by omega) < v := by
    rintro ⟨y, hy, hyv⟩
    have hyL : y ∈ Lc := Multiset.mem_coe.mp (hLc_coe.symm ▸ hy)
    rcases List.getElem_of_mem hyL with ⟨i, hi, rfl⟩
    cases i with
    | zero => exact hyv
    | succ m =>
      have hrel := List.pairwise_iff_getElem.mp hLc_sort 0 (m + 1) (by omega) hi (by omega)
      omega
  have hLb0_le : Lb[0]'(by omega) ≤ w := hLb_le _ (List.getElem_mem (by omega))
  have hLc0_le : Lc[0]'(by omega) ≤ v := hLc_le _ (List.getElem_mem (by omega))
  have hsum_lt : Lb[0]'(by omega) + Lc[0]'(by omega) ≤ w + v - 1 := by
    rcases hnot_eq with h1 | h2
    · have := hLb0_lt h1; omega
    · have := hLc0_lt h2; omega
  by_cases hLc2 : Lc[0]'(by omega) ≤ 2 ∨ 3 ≤ Lb[0]'(by omega)
  · have hhead : Lc[0]'(by omega) ≤ 2 ∨
        (3 ≤ Lb[0]'(by omega) ∧ 3 ≤ Lc[0]'(by omega) ∧
          Lb[0]'(by omega) + Lc[0]'(by omega) ≤ w + v - 1) := by
      rcases hLc2 with h | h
      · exact Or.inl h
      · by_cases h2 : Lc[0]'(by omega) ≤ 2
        · exact Or.inl h2
        · exact Or.inr ⟨h, by omega, hsum_lt⟩
    rcases dual_helly_2edge_p3 hp3 hq5 hpq hs2 hw3 hv3 hwv7 hLb_sort hLc_sort hLb_pos hLc_pos
        hLb_le hLc_le rfl rfl rfl rfl hB2 hC2 hhead (by omega) hSB_id hSC_id hSB_w3 hSC_v3 with
      ⟨jc, hlo, hhi, h1, h2, h3, h4, h5, h6⟩ | ⟨kb, hlo, hhi, h1, h2, h3, h4, h5, h6⟩
    · exact realizable_swap_bc (realizable_of_6ineq_p3 hp3 hq5 hs2 hd_eq hv3 hw3 (by omega)
        hc_dec hb_dec hLc_coe hLb_coe hLc_sort hLb_sort hLc_pos hLb_pos hLc_le hLb_le
        rfl rfl rfl rfl (by omega) hSC_id hSB_id hlo hhi h1 h2 h3 h4 h5 h6)
    · exact realizable_of_6ineq_p3 hp3 hq5 hs2 hd_eq hw3 hv3 hwv7
        hb_dec hc_dec hLb_coe hLc_coe hLb_sort hLc_sort hLb_pos hLc_pos hLb_le hLc_le
        rfl rfl rfl rfl (by omega) hSB_id hSC_id hlo hhi h1 h2 h3 h4 h5 h6
  · have hLb2 : Lb[0]'(by omega) ≤ 2 := by omega
    rcases dual_helly_2edge_p3 hp3 hq5 hpq hs2 hv3 hw3 (by omega) hLc_sort hLb_sort hLc_pos hLb_pos
        hLc_le hLb_le rfl rfl rfl rfl hC2 hB2 (Or.inl hLb2) (by omega) hSC_id hSB_id hSC_v3 hSB_w3 with
      ⟨kb, hlo, hhi, h1, h2, h3, h4, h5, h6⟩ | ⟨jc, hlo, hhi, h1, h2, h3, h4, h5, h6⟩
    · exact realizable_of_6ineq_p3 hp3 hq5 hs2 hd_eq hw3 hv3 hwv7
        hb_dec hc_dec hLb_coe hLc_coe hLb_sort hLc_sort hLb_pos hLc_pos hLb_le hLc_le
        rfl rfl rfl rfl (by omega) hSB_id hSC_id hlo hhi h1 h2 h3 h4 h5 h6
    · exact realizable_swap_bc (realizable_of_6ineq_p3 hp3 hq5 hs2 hd_eq hv3 hw3 (by omega)
        hc_dec hb_dec hLc_coe hLb_coe hLc_sort hLb_sort hLc_pos hLb_pos hLc_le hLb_le
        rfl rfl rfl rfl (by omega) hSC_id hSB_id hlo hhi h1 h2 h3 h4 h5 h6)

private def HasFacesState (r d s nb nc : ℕ) (F : Fin r → ℕ)
    (bw : Fin nb → ℕ) (bc : Fin nc → ℕ)
    (wTouch : Fin nb → Fin r → Prop) (cTouch : Fin nc → Fin r → Prop)
    (adj : Fin nb → Fin nc → Prop) (b_ext c_ext : Multiset ℕ) : Prop :=
  ∃ (x y z : Perm (Fin d)) (G : Fin r → Fin d) (W : Fin nb → Fin d) (C : Fin nc → Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (List.ofFn F : Multiset ℕ) + Multiset.replicate s 1 ∧
    (∀ t, oL x (G t) = F t) ∧ (∀ t₁ t₂, t₁ ≠ t₂ → ¬ x.SameCycle (G t₁) (G t₂)) ∧
    (∀ i, oL y (W i) = bw i) ∧ (∀ i₁ i₂, i₁ ≠ i₂ → ¬ y.SameCycle (W i₁) (W i₂)) ∧
    (∀ j, oL z (C j) = bc j) ∧ (∀ j₁ j₂, j₁ ≠ j₂ → ¬ z.SameCycle (C j₁) (C j₂)) ∧
    fullCycleType y = (List.ofFn bw : Multiset ℕ) + b_ext ∧
    fullCycleType z = (List.ofFn bc : Multiset ℕ) + c_ext ∧
    (∀ i t, wTouch i t → ∃ e : Fin d, y.SameCycle (W i) e ∧ x.SameCycle (G t) (y e)) ∧
    (∀ j t, cTouch j t → ∃ e : Fin d, z.SameCycle (C j) e ∧ x.SameCycle (G t) (y e)) ∧
    (∀ i j, adj i j → ∃ e : Fin d, y.SameCycle (W i) e ∧ z.SameCycle (C j) e)

private lemma facesState_cast {r d d' s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (hd : d = d')
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d' s nb nc F bw bc wTouch cTouch adj b_ext c_ext := by
  subst hd; exact h

private lemma facesState_to_realizable {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = (List.ofFn F : Multiset ℕ) + Multiset.replicate s 1 ∧
      fullCycleType y = (List.ofFn bw : Multiset ℕ) + b_ext ∧
      fullCycleType z = (List.ofFn bc : Multiset ℕ) + c_ext ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, _, _, _, hxyz, htr, hfx, _, _, _, _, _, _, hfy, hfz, _, _, _⟩
  exact ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩

private lemma facesState_weaken {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch wTouch' : Fin nb → Fin r → Prop}
    {cTouch cTouch' : Fin nc → Fin r → Prop}
    {adj adj' : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (hw : ∀ i t, wTouch' i t → wTouch i t)
    (hc : ∀ j t, cTouch' j t → cTouch j t)
    (ha : ∀ i j, adj' i j → adj i j)
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d s nb nc F bw bc wTouch' cTouch' adj' b_ext c_ext := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  exact ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz,
    fun i t ht => hwt i t (hw i t ht),
    fun j t ht => hct j t (hc j t ht),
    fun i j hij => hadj i j (ha i j hij)⟩

private lemma facesState_congr {r d d' s nb nc : ℕ} {F F' : Fin r → ℕ}
    {bw bw' : Fin nb → ℕ} {bc bc' : Fin nc → ℕ}
    {wTouch wTouch' : Fin nb → Fin r → Prop} {cTouch cTouch' : Fin nc → Fin r → Prop}
    {adj adj' : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (hd : d = d') (hF : F = F') (hbw : bw = bw') (hbc : bc = bc')
    (hw : ∀ i t, wTouch' i t → wTouch i t)
    (hc : ∀ j t, cTouch' j t → cTouch j t)
    (ha : ∀ i j, adj' i j → adj i j)
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d' s nb nc F' bw' bc' wTouch' cTouch' adj' b_ext c_ext := by
  subst hd hF hbw hbc
  exact facesState_weaken hw hc ha h

private lemma facesState_symm_bc {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d s nc nb F bc bw cTouch wTouch (fun j i => adj i j) c_ext b_ext := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  have hxyz' : x⁻¹ * z⁻¹ * y⁻¹ = 1 := by
    calc x⁻¹ * z⁻¹ * y⁻¹ = (y * z * x)⁻¹ := by group
      _ = (x⁻¹ * (x * y * z) * x)⁻¹ := by group
      _ = 1 := by rw [hxyz]; group
  have htr' : Transitive x⁻¹ z⁻¹ y⁻¹ := by
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({g⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, z⁻¹, g⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : g⁻¹ ∈ ({x⁻¹, g⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    intro i j
    rcases htr i j with ⟨g, hg, hij⟩
    exact ⟨g, hsub hg, hij⟩
  have hzi : z⁻¹ = x * y := by
    calc z⁻¹ = (x * y * z) * z⁻¹ := by rw [hxyz, one_mul]
      _ = x * y := by group
  have hface_iff : ∀ t e, x⁻¹.SameCycle (G t) (z⁻¹ e) ↔ x.SameCycle (G t) (y e) := by
    intro t e
    rw [sameCycle_inv_iff, hzi, Perm.mul_apply]
    exact ⟨fun hc => hc.trans ⟨-1, by simp⟩, fun hc => hc.trans ⟨1, rfl⟩⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, G, C, W, hxyz', htr',
    by rw [fullCycleType_inv, hfx],
    fun t => by rw [oL_inv, hG t],
    fun t₁ t₂ hne hc => hGd t₁ t₂ hne ((sameCycle_inv_iff x _ _).mp hc),
    fun j => by rw [oL_inv, hC j],
    fun j₁ j₂ hne hc => hCd j₁ j₂ hne ((sameCycle_inv_iff z _ _).mp hc),
    fun i => by rw [oL_inv, hW i],
    fun i₁ i₂ hne hc => hWd i₁ i₂ hne ((sameCycle_inv_iff y _ _).mp hc),
    by rw [fullCycleType_inv, hfz],
    by rw [fullCycleType_inv, hfy],
    ?_, ?_, ?_⟩
  · intro j t hj
    rcases hct j t hj with ⟨e, hCe, hge⟩
    exact ⟨e, (sameCycle_inv_iff z _ _).mpr hCe, (hface_iff t e).mpr hge⟩
  · intro i t hi
    rcases hwt i t hi with ⟨e, hWe, hge⟩
    exact ⟨e, (sameCycle_inv_iff y _ _).mpr hWe, (hface_iff t e).mpr hge⟩
  · intro j i hij
    rcases hadj i j hij with ⟨e, hWe, hCe⟩
    exact ⟨e, (sameCycle_inv_iff z _ _).mpr hCe, (sameCycle_inv_iff y _ _).mpr hWe⟩

private lemma facesState_trim {r d s nb₀ nc₀ nb nc : ℕ}
    (hnb : nb₀ ≤ nb) (hnc : nc₀ ≤ nc) {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d s nb₀ nc₀ F
      (fun i => bw (Fin.castLE hnb i)) (fun j => bc (Fin.castLE hnc j))
      (fun i t => wTouch (Fin.castLE hnb i) t) (fun j t => cTouch (Fin.castLE hnc j) t)
      (fun i j => adj (Fin.castLE hnb i) (Fin.castLE hnc j))
      ((List.ofFn (fun i : Fin (nb - nb₀) => bw ⟨nb₀ + i.val, by omega⟩) : Multiset ℕ) + b_ext)
      ((List.ofFn (fun j : Fin (nc - nc₀) => bc ⟨nc₀ + j.val, by omega⟩) : Multiset ℕ) + c_ext) := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  refine ⟨x, y, z, G, fun i => W (Fin.castLE hnb i), fun j => C (Fin.castLE hnc j),
    hxyz, htr, hfx, hG, hGd,
    fun i => hW _, fun i₁ i₂ hne => hWd _ _ (fun heq => hne (Fin.castLE_injective hnb heq)),
    fun j => hC _, fun j₁ j₂ hne => hCd _ _ (fun heq => hne (Fin.castLE_injective hnc heq)),
    by rw [hfy, ofFn_split_multiset hnb bw, add_assoc],
    by rw [hfz, ofFn_split_multiset hnc bc, add_assoc],
    fun i t ht => hwt _ t ht, fun j t ht => hct _ t ht, fun i j hij => hadj _ _ hij⟩

private lemma facesState_add_black_leaf {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) :
    HasFacesState r (d + 1) s nb (nc + 1)
      (Function.update F t₀ (F t₀ + 1))
      (Function.update bw i₀ (bw i₀ + 1)) (Fin.snoc bc 1)
      wTouch (Fin.snoc cTouch (fun t => t = t₀))
      (fun i j => j.lastCases (i = i₀) (fun j0 => adj i j0))
      b_ext c_ext := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  rcases hwt i₀ t₀ hit with ⟨u, hWu, hGu⟩
  rcases lift_opW hxyz htr u with
    ⟨hxyz', htr', hfx', hfy', hfz', _, hoLz0, _, hy_other, hy_same, hz_pres⟩
  let ty := swap (y u).succ (0 : Fin (d + 1))
  let tsw := swap u.succ (0 : Fin (d + 1))
  let x' := ext0 x * ty
  let y' := ext0 y * tsw
  let z' := ext0 z
  have hnx : ¬ (ext0 x).SameCycle (y u).succ 0 := ext0_not_sameCycle_zero x (y u)
  have hx'_same : ∀ e : Fin d, x.SameCycle (G t₀) e →
      x'.SameCycle (G t₀).succ e.succ ∧ oL x' e.succ = F t₀ + 1 := by
    intro e he
    have h1 : (ext0 x).SameCycle (y u).succ (G t₀).succ :=
      (ext0_sameCycle_succ x (y u) (G t₀)).mpr hGu.symm
    have h2 : (ext0 x).SameCycle (y u).succ e.succ :=
      (ext0_sameCycle_succ x (y u) e).mpr (hGu.symm.trans he)
    have hsc1 : x'.SameCycle (y u).succ (G t₀).succ :=
      (sameCycle_mul_swap (ext0 x) hnx (G t₀).succ).mpr (Or.inl h1)
    have hsc2 : x'.SameCycle (y u).succ e.succ :=
      (sameCycle_mul_swap (ext0 x) hnx e.succ).mpr (Or.inl h2)
    refine ⟨hsc1.symm.trans hsc2, ?_⟩
    rw [← oL_of_sameCycle hsc2, oL_mul_swap_left (ext0 x) hnx, ext0_oL_succ, ext0_oL_zero,
      ← oL_of_sameCycle hGu, hG t₀]
  have hx'_t0_0 : x'.SameCycle (G t₀).succ 0 := by
    have h1 : x'.SameCycle (y u).succ (G t₀).succ :=
      (sameCycle_mul_swap (ext0 x) hnx (G t₀).succ).mpr
        (Or.inl ((ext0_sameCycle_succ x (y u) (G t₀)).mpr hGu.symm))
    have h2 : x'.SameCycle (y u).succ 0 :=
      (sameCycle_mul_swap (ext0 x) hnx 0).mpr (Or.inr (SameCycle.refl _ 0))
    exact h1.symm.trans h2
  have hx'_other : ∀ t : Fin r, t ≠ t₀ →
      (∀ e : Fin d, x'.SameCycle (G t).succ e.succ ↔ x.SameCycle (G t) e) ∧
      oL x' (G t).succ = F t ∧ ¬ x'.SameCycle (G t₀).succ (G t).succ := by
    intro t ht
    have hne : ¬ x.SameCycle (G t₀) (G t) := hGd t₀ t ht.symm
    have ha : ¬ (ext0 x).SameCycle (y u).succ (G t).succ := fun hc =>
      hne (hGu.trans ((ext0_sameCycle_succ x (y u) (G t)).mp hc))
    have hb : ¬ (ext0 x).SameCycle (0 : Fin (d + 1)) (G t).succ := fun hc =>
      ext0_not_sameCycle_zero x (G t) hc.symm
    refine ⟨fun e => by rw [sameCycle_mul_swap_other (ext0 x) ha hb, ext0_sameCycle_succ],
      by rw [oL_mul_swap_other (ext0 x) ha hb, ext0_oL_succ, hG t], ?_⟩
    intro hsc
    have h1 : x'.SameCycle (y u).succ (G t₀).succ :=
      (sameCycle_mul_swap (ext0 x) hnx (G t₀).succ).mpr
        (Or.inl ((ext0_sameCycle_succ x (y u) (G t₀)).mpr hGu.symm))
    rcases (sameCycle_mul_swap (ext0 x) hnx (G t).succ).mp (h1.trans hsc) with hca | hcb
    · exact ha hca
    · exact hb hcb
  have hoL_xyu : oL x (y u) = F t₀ := by rw [← oL_of_sameCycle hGu, hG t₀]
  have hfx_new : fullCycleType x' =
      (List.ofFn (Function.update F t₀ (F t₀ + 1)) : Multiset ℕ) + Multiset.replicate s 1 := by
    rw [hoL_xyu, hfx] at hfx'
    have hupd := ofFn_update_add_one F t₀
    have h1 : fullCycleType x' + {F t₀} =
        ((List.ofFn (Function.update F t₀ (F t₀ + 1)) : Multiset ℕ) + Multiset.replicate s 1) + {F t₀} := by
      calc fullCycleType x' + {F t₀}
          = (List.ofFn F : Multiset ℕ) + Multiset.replicate s 1 + {F t₀ + 1} := hfx'
        _ = ((List.ofFn F : Multiset ℕ) + {F t₀ + 1}) + Multiset.replicate s 1 := by abel
        _ = ((List.ofFn (Function.update F t₀ (F t₀ + 1)) : Multiset ℕ) + {F t₀}) +
              Multiset.replicate s 1 := by rw [← hupd]
        _ = ((List.ofFn (Function.update F t₀ (F t₀ + 1)) : Multiset ℕ) +
              Multiset.replicate s 1) + {F t₀} := by abel
    exact add_right_cancel h1
  have hoL_yu : oL y u = bw i₀ := by rw [← oL_of_sameCycle hWu, hW i₀]
  have hfy_new : fullCycleType y' =
      (List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext := by
    rw [hoL_yu, hfy] at hfy'
    have hupd := ofFn_update_add_one bw i₀
    have h1 : fullCycleType y' + {bw i₀} =
        ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext) + {bw i₀} := by
      calc fullCycleType y' + {bw i₀}
          = (List.ofFn bw : Multiset ℕ) + b_ext + {bw i₀ + 1} := hfy'
        _ = ((List.ofFn bw : Multiset ℕ) + {bw i₀ + 1}) + b_ext := by abel
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + {bw i₀}) + b_ext := by
            rw [← hupd]
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext) + {bw i₀} := by abel
    exact add_right_cancel h1
  have hfz_new : fullCycleType z' = (List.ofFn (Fin.snoc bc 1) : Multiset ℕ) + c_ext := by
    rw [hfz', hfz, ofFn_snoc_multiset]; abel
  let G' : Fin r → Fin (d + 1) := fun t => (G t).succ
  let W' : Fin nb → Fin (d + 1) := fun i => (W i).succ
  let C' : Fin (nc + 1) → Fin (d + 1) := Fin.snoc (fun j => (C j).succ) 0
  have hy'_same_succ : ∀ e : Fin d, y'.SameCycle u.succ e.succ ↔ y.SameCycle u e := fun e =>
    sameCycle_mul_swap_zero_iff y u u e
  have hy'_map_succ : ∀ t : Fin r, ∀ e : Fin d,
      x.SameCycle (G t) (y e) → x'.SameCycle (G' t) (y' e.succ) := by
    intro t e hge
    by_cases heu : e = u
    · subst heu
      have ht_eq : t = t₀ := by
        by_contra hne
        exact hGd t₀ t (Ne.symm hne) (hGu.trans hge.symm)
      subst ht_eq
      have hy0 : y' e.succ = 0 := by simp [y', tsw, ext0_zero]
      rw [hy0]; exact hx'_t0_0
    · have hne : e.succ ≠ u.succ := fun hc => heu (Fin.succ_injective _ hc)
      have hye : y' e.succ = (y e).succ := by
        simp [y', tsw, swap_apply_of_ne_of_ne hne (Fin.succ_ne_zero e), ext0_succ]
      rw [hye]
      by_cases ht : t = t₀
      · subst ht; exact (hx'_same (y e) hge).1
      · exact ((hx'_other t ht).1 (y e)).mpr hge
  refine ⟨x', y', z', G', W', C', hxyz', htr', hfx_new, ?_, ?_, ?_, ?_, ?_, ?_,
    hfy_new, hfz_new, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = t₀
    · subst ht; simp only [G', Function.update_self]; exact (hx'_same (G t) (SameCycle.refl _ _)).2
    · simp only [G', Function.update_of_ne ht]; exact (hx'_other t ht).2.1
  · intro t₁ t₂ hne
    by_cases h1 : t₁ = t₀
    · subst h1; exact (hx'_other t₂ hne.symm).2.2
    · by_cases h2 : t₂ = t₀
      · subst h2; intro hc; exact (hx'_other t₁ h1).2.2 hc.symm
      · intro hc; exact hGd t₁ t₂ hne (((hx'_other t₁ h1).1 (G t₂)).mp hc)
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp only [W', Function.update_self]
      rw [(hy_same (W i) hWu.symm).1, hW i]
    · simp only [W', Function.update_of_ne hi]
      have hns : ¬ y.SameCycle u (W i) := fun hc => hWd i₀ i (Ne.symm hi) (hWu.trans hc)
      rw [(hy_other (W i) hns).1, hW i]
  · intro i₁ i₂ hne hsc
    exact hWd i₁ i₂ hne ((sameCycle_mul_swap_zero_iff y u (W i₁) (W i₂)).mp hsc)
  · intro j
    induction j using Fin.lastCases with
    | last => simp only [C', Fin.snoc_last]; exact hoLz0
    | cast j0 => simp only [C', Fin.snoc_castSucc]; rw [(hz_pres (C j0)).1, hC j0]
  · intro j₁ j₂
    induction j₁ using Fin.lastCases with
    | last =>
      induction j₂ using Fin.lastCases with
      | last => intro hne; exact absurd rfl hne
      | cast j0 =>
        intro _ hsc; simp only [C', Fin.snoc_last, Fin.snoc_castSucc] at hsc
        exact ext0_not_sameCycle_zero z (C j0) hsc.symm
    | cast i0 =>
      induction j₂ using Fin.lastCases with
      | last =>
        intro _ hsc; simp only [C', Fin.snoc_last, Fin.snoc_castSucc] at hsc
        exact ext0_not_sameCycle_zero z (C i0) hsc
      | cast j0 =>
        intro hne hsc; simp only [C', Fin.snoc_castSucc] at hsc
        exact hCd i0 j0 (fun hc => hne (by rw [hc])) (((hz_pres (C i0)).2 (C j0)).mp hsc)
  · intro i t ht
    rcases hwt i t ht with ⟨e, hWe, hge⟩
    exact ⟨e.succ, (sameCycle_mul_swap_zero_iff y u (W i) e).mpr hWe, hy'_map_succ t e hge⟩
  · intro j t
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last, C']
      rintro rfl
      refine ⟨0, SameCycle.refl _ _, ?_⟩
      have hy0 : y' 0 = (y u).succ := by simp [y', tsw, ext0_succ]
      rw [hy0]; exact (hx'_same (y u) hGu).1
    | cast j0 =>
      simp only [Fin.snoc_castSucc, C']
      intro hj
      rcases hct j0 t hj with ⟨e, hCe, hge⟩
      exact ⟨e.succ, ((hz_pres (C j0)).2 e).mpr hCe, hy'_map_succ t e hge⟩
  · intro i j
    induction j using Fin.lastCases with
    | last =>
      simp only [C', Fin.snoc_last, Fin.lastCases_last]
      rintro rfl
      have hsc_u0 : y'.SameCycle u.succ 0 :=
        (sameCycle_mul_swap (ext0 y) (ext0_not_sameCycle_zero y u) 0).mpr (Or.inr (SameCycle.refl _ 0))
      have hsc_Wi_u : y'.SameCycle (W i).succ u.succ :=
        (sameCycle_mul_swap_zero_iff y u (W i) u).mpr hWu
      exact ⟨0, hsc_Wi_u.trans hsc_u0, SameCycle.refl _ _⟩
    | cast j0 =>
      simp only [C', Fin.snoc_castSucc, Fin.lastCases_castSucc]
      intro hij
      rcases hadj i j0 hij with ⟨e, hWe, hCe⟩
      exact ⟨e.succ, (sameCycle_mul_swap_zero_iff y u (W i) e).mpr hWe, ((hz_pres (C j0)).2 e).mpr hCe⟩

private lemma facesState_add_white_leaf {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (j₀ : Fin nc) (t₀ : Fin r) (hjt : cTouch j₀ t₀) :
    HasFacesState r (d + 1) s (nb + 1) nc
      (Function.update F t₀ (F t₀ + 1))
      (Fin.snoc bw 1) (Function.update bc j₀ (bc j₀ + 1))
      (Fin.snoc wTouch (fun t => t = t₀)) cTouch
      (fun i j => i.lastCases (j = j₀) (fun i0 => adj i0 j))
      b_ext c_ext :=
  facesState_symm_bc (facesState_add_black_leaf (facesState_symm_bc h) j₀ t₀ hjt)

private lemma facesState_add_digon {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (j₀ : Fin nc) (hadj0 : adj i₀ j₀) :
    HasFacesState r (d + 1) (s + 1) nb nc F
      (Function.update bw i₀ (bw i₀ + 1)) (Function.update bc j₀ (bc j₀ + 1))
      wTouch cTouch adj b_ext c_ext := by
  rcases h with ⟨x, y, z, G, W, C, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz, hwt, hct, hadj⟩
  rcases hadj i₀ j₀ hadj0 with ⟨u, hWu, hCu⟩
  rcases lift_opA hxyz htr u with
    ⟨hxyz', htr', hfx', hfy', hfz', hy_other, hy_same, hz_other, hz_same⟩
  let tsw := swap u.succ (0 : Fin (d + 1))
  let x' := tsw * ext0 x * tsw
  let y' := tsw * ext0 y
  let z' := ext0 z * tsw
  have htsw_inv : tsw * tsw = 1 := swap_mul_self _ _
  have hsc_x' : ∀ a b : Fin (d + 1), x'.SameCycle a b ↔ (ext0 x).SameCycle (tsw a) (tsw b) := by
    intro a b
    have hpow : ∀ n : ℤ, x' ^ n = tsw * (ext0 x ^ n) * tsw := fun n => by
      have h1 : x' = tsw * ext0 x * tsw⁻¹ := by rw [swap_inv]
      rw [h1, conj_zpow, swap_inv]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h1 := congrArg tsw hn
      rw [hpow n, Perm.mul_apply, Perm.mul_apply, swap_apply_self] at h1
      exact h1
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      rw [hpow n, Perm.mul_apply, Perm.mul_apply, hn, swap_apply_self]
  have hoL_x' : ∀ a : Fin (d + 1), oL x' a = oL (ext0 x) (tsw a) := by
    intro a
    simp only [oL]
    refine Finset.card_bij (fun v _ => tsw v) ?_ ?_ ?_
    · intro v hv; rw [mem_orbSet] at hv ⊢; exact (hsc_x' a v).mp hv
    · intro v1 _ v2 _ h; exact tsw.injective h
    · intro b hb; refine ⟨tsw b, ?_, swap_apply_self _ _ b⟩
      rw [mem_orbSet] at hb ⊢; exact (hsc_x' a (tsw b)).mpr (by simpa [tsw] using hb)
  have hfx_new : fullCycleType x' = (List.ofFn F : Multiset ℕ) + Multiset.replicate (s + 1) 1 := by
    rw [hfx', hfx, Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  have hoL_yu : oL y u = bw i₀ := by rw [← oL_of_sameCycle hWu, hW i₀]
  have hfy_new : fullCycleType y' =
      (List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext := by
    rw [hoL_yu, hfy] at hfy'
    have hupd := ofFn_update_add_one bw i₀
    have h1 : fullCycleType y' + {bw i₀} =
        ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext) + {bw i₀} := by
      calc fullCycleType y' + {bw i₀}
          = (List.ofFn bw : Multiset ℕ) + b_ext + {bw i₀ + 1} := hfy'
        _ = ((List.ofFn bw : Multiset ℕ) + {bw i₀ + 1}) + b_ext := by abel
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + {bw i₀}) + b_ext := by
            rw [← hupd]
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + 1)) : Multiset ℕ) + b_ext) + {bw i₀} := by abel
    exact add_right_cancel h1
  have hoL_zu : oL z u = bc j₀ := by rw [← oL_of_sameCycle hCu, hC j₀]
  have hfz_new : fullCycleType z' =
      (List.ofFn (Function.update bc j₀ (bc j₀ + 1)) : Multiset ℕ) + c_ext := by
    rw [hoL_zu, hfz] at hfz'
    have hupd := ofFn_update_add_one bc j₀
    have h1 : fullCycleType z' + {bc j₀} =
        ((List.ofFn (Function.update bc j₀ (bc j₀ + 1)) : Multiset ℕ) + c_ext) + {bc j₀} := by
      calc fullCycleType z' + {bc j₀}
          = (List.ofFn bc : Multiset ℕ) + c_ext + {bc j₀ + 1} := hfz'
        _ = ((List.ofFn bc : Multiset ℕ) + {bc j₀ + 1}) + c_ext := by abel
        _ = ((List.ofFn (Function.update bc j₀ (bc j₀ + 1)) : Multiset ℕ) + {bc j₀}) + c_ext := by
            rw [← hupd]
        _ = ((List.ofFn (Function.update bc j₀ (bc j₀ + 1)) : Multiset ℕ) + c_ext) + {bc j₀} := by abel
    exact add_right_cancel h1
  let G' : Fin r → Fin (d + 1) := fun t => tsw (G t).succ
  let W' : Fin nb → Fin (d + 1) := fun i => (W i).succ
  let C' : Fin nc → Fin (d + 1) := fun j => (C j).succ
  refine ⟨x', y', z', G', W', C', hxyz', htr', hfx_new, ?_, ?_, ?_, ?_, ?_, ?_,
    hfy_new, hfz_new, ?_, ?_, ?_⟩
  · intro t; rw [hoL_x', show tsw (G' t) = (G t).succ by simp [G', tsw], ext0_oL_succ, hG t]
  · intro t₁ t₂ hne hsc
    rw [hsc_x'] at hsc
    simp only [G', tsw, swap_apply_self] at hsc
    exact hGd t₁ t₂ hne ((ext0_sameCycle_succ x _ _).mp hsc)
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp only [W', Function.update_self]; rw [(hy_same (W i) hWu.symm).1, hW i]
    · simp only [W', Function.update_of_ne hi]
      have hns : ¬ y.SameCycle u (W i) := fun hc => hWd i₀ i (Ne.symm hi) (hWu.trans hc)
      rw [(hy_other (W i) hns).1, hW i]
  · intro i₁ i₂ hne hsc
    exact hWd i₁ i₂ hne ((sameCycle_swap_zero_mul_iff y u (W i₁) (W i₂)).mp hsc)
  · intro j
    by_cases hj : j = j₀
    · subst hj; simp only [C', Function.update_self]; rw [(hz_same (C j) hCu.symm).1, hC j]
    · simp only [C', Function.update_of_ne hj]
      have hns : ¬ z.SameCycle u (C j) := fun hc => hCd j₀ j (Ne.symm hj) (hCu.trans hc)
      rw [(hz_other (C j) hns).1, hC j]
  · intro j₁ j₂ hne hsc
    exact hCd j₁ j₂ hne ((sameCycle_mul_swap_zero_iff z u (C j₁) (C j₂)).mp hsc)
  · intro i t ht
    rcases hwt i t ht with ⟨e, hWe, hge⟩
    refine ⟨e.succ, (sameCycle_swap_zero_mul_iff y u (W i) e).mpr hWe, ?_⟩
    rw [hsc_x']
    have hye : tsw (y' e.succ) = (y e).succ := by simp [y', tsw, ext0_succ]
    rw [hye, show tsw (G' t) = (G t).succ by simp [G', tsw]]
    exact (ext0_sameCycle_succ x _ _).mpr hge
  · intro j t ht
    rcases hct j t ht with ⟨e, hCe, hge⟩
    refine ⟨e.succ, (sameCycle_mul_swap_zero_iff z u (C j) e).mpr hCe, ?_⟩
    rw [hsc_x']
    have hye : tsw (y' e.succ) = (y e).succ := by simp [y', tsw, ext0_succ]
    rw [hye, show tsw (G' t) = (G t).succ by simp [G', tsw]]
    exact (ext0_sameCycle_succ x _ _).mpr hge
  · intro i j hij
    rcases hadj i j hij with ⟨e, hWe, hCe⟩
    exact ⟨e.succ, (sameCycle_swap_zero_mul_iff y u (W i) e).mpr hWe,
      (sameCycle_mul_swap_zero_iff z u (C j) e).mpr hCe⟩

private lemma facesState_add_digons (k : ℕ) {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (j₀ : Fin nc) (hadj0 : adj i₀ j₀) :
    HasFacesState r (d + k) (s + k) nb nc F
      (Function.update bw i₀ (bw i₀ + k)) (Function.update bc j₀ (bc j₀ + k))
      wTouch cTouch adj b_ext c_ext := by
  induction k with
  | zero =>
    simpa [Function.update_eq_self] using h
  | succ k ih =>
    have h1 := facesState_add_digon ih i₀ j₀ hadj0
    have hbw : Function.update (Function.update bw i₀ (bw i₀ + k)) i₀
        (Function.update bw i₀ (bw i₀ + k) i₀ + 1) = Function.update bw i₀ (bw i₀ + (k + 1)) := by
      simp [Function.update_self, Function.update_idem, add_assoc]
    have hbc : Function.update (Function.update bc j₀ (bc j₀ + k)) j₀
        (Function.update bc j₀ (bc j₀ + k) j₀ + 1) = Function.update bc j₀ (bc j₀ + (k + 1)) := by
      simp [Function.update_self, Function.update_idem, add_assoc]
    rw [hbw, hbc] at h1
    simpa [add_assoc] using h1

private lemma facesState_attach_digon_C {r d s nb nc y : ℕ} (hy : 1 ≤ y) {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) :
    HasFacesState r (d + y) (s + (y - 1)) nb nc
      (Function.update F t₀ (F t₀ + 1))
      (Function.update bw i₀ (bw i₀ + y)) bc
      wTouch cTouch adj b_ext ({y} + c_ext) := by
  have h1 := facesState_add_black_leaf h i₀ t₀ hit
  have h2 := facesState_add_digons (y - 1) h1 i₀ (Fin.last nc) (by simp)
  have h3 := facesState_trim (le_refl nb) (Nat.le_succ nc) h2
  have hlen : d + 1 + (y - 1) = d + y := by clear * - hy; omega
  have hbw_eq : (fun i => Function.update (Function.update bw i₀ (bw i₀ + 1)) i₀
      (Function.update bw i₀ (bw i₀ + 1) i₀ + (y - 1)) (Fin.castLE le_rfl i)) =
      Function.update bw i₀ (bw i₀ + y) := by
    funext i
    by_cases hi : i = i₀
    · subst hi; simp; clear * - hy; omega
    · simp [hi]
  have hbc_eq : (fun j : Fin nc => Function.update (Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc)
      ((Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc) + (y - 1)) (Fin.castLE (Nat.le_succ nc) j)) = bc := by
    funext j
    have hne : Fin.castLE (Nat.le_succ nc) j ≠ Fin.last nc := Fin.castSucc_ne_last j
    rw [Function.update_of_ne hne]
    exact Fin.snoc_castSucc _ _ j
  have hcext_eq :
      (List.ofFn (fun j : Fin (nc + 1 - nc) => Function.update (Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc)
        ((Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc) + (y - 1)) ⟨nc + j.val, by omega⟩) : Multiset ℕ) = {y} := by
    have hsub : nc + 1 - nc = 1 := by omega
    have hL : List.ofFn (fun j : Fin (nc + 1 - nc) => Function.update (Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc)
        ((Fin.snoc bc 1 : Fin (nc + 1) → ℕ) (Fin.last nc) + (y - 1)) ⟨nc + j.val, by omega⟩) = [y] := by
      apply List.ext_getElem
      · simp
      · intro k hk1 hk2
        have hk0 : k = 0 := by simp at hk2; omega
        subst hk0
        simp only [List.getElem_ofFn, List.getElem_cons_zero]
        have hlast : (⟨nc + 0, by omega⟩ : Fin (nc + 1)) = Fin.last nc := Fin.ext (by simp)
        rw [hlast, Function.update_self, Fin.snoc_last]; clear * - hy; omega
    rw [hL]; rfl
  have hbext_eq :
      (List.ofFn (fun i : Fin (nb - nb) => Function.update (Function.update bw i₀ (bw i₀ + 1)) i₀
        (Function.update bw i₀ (bw i₀ + 1) i₀ + (y - 1)) ⟨nb + i.val, by omega⟩) : Multiset ℕ) = 0 := by
    have : nb - nb = 0 := Nat.sub_self nb
    have hL : (List.ofFn (fun i : Fin (nb - nb) =>
        Function.update (Function.update bw i₀ (bw i₀ + 1)) i₀
          (Function.update bw i₀ (bw i₀ + 1) i₀ + (y - 1)) ⟨nb + i.val, by omega⟩)).length = 0 := by
      simp
    rw [List.eq_nil_of_length_eq_zero hL]; rfl
  have hct_eq : (fun j t => (Fin.snoc cTouch (fun t => t = t₀) : Fin (nc + 1) → Fin r → Prop)
      (Fin.castLE (Nat.le_succ nc) j) t) = cTouch := by
    funext j t; exact congrFun (Fin.snoc_castSucc _ _ j) t
  have hadj_eq : (fun i j => (Fin.castLE (Nat.le_succ nc) j).lastCases (Fin.castLE le_rfl i = i₀)
      (fun j0 => adj (Fin.castLE le_rfl i) j0)) = adj := by
    funext i j
    have hcast : Fin.castLE (Nat.le_succ nc) j = Fin.castSucc j := Fin.ext rfl
    rw [hcast, Fin.lastCases_castSucc]; rfl
  rw [hbw_eq, hbc_eq, hcext_eq, hbext_eq, zero_add, hct_eq, hadj_eq] at h3
  exact facesState_cast hlen h3

private lemma facesState_attach_digon_W {r d s nb nc x : ℕ} (hx : 1 ≤ x) {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (j₀ : Fin nc) (t₀ : Fin r) (hjt : cTouch j₀ t₀) :
    HasFacesState r (d + x) (s + (x - 1)) nb nc
      (Function.update F t₀ (F t₀ + 1))
      bw (Function.update bc j₀ (bc j₀ + x))
      wTouch cTouch adj ({x} + b_ext) c_ext :=
  facesState_symm_bc (facesState_attach_digon_C hx (facesState_symm_bc h) j₀ t₀ hjt)

private lemma facesState_add_loop2 {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) :
    HasFacesState r (d + 2) (s + 1) nb nc
      (Function.update F t₀ (F t₀ + 1))
      (Function.update bw i₀ (bw i₀ + 2)) bc
      wTouch cTouch adj b_ext ({2} + c_ext) :=
  facesState_attach_digon_C (y := 2) (by omega) h i₀ t₀ hit

private lemma facesState_add_loop2_iter (k : ℕ) {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) :
    HasFacesState r (d + 2 * k) (s + k) nb nc
      (Function.update F t₀ (F t₀ + k))
      (Function.update bw i₀ (bw i₀ + 2 * k)) bc
      wTouch cTouch adj b_ext (Multiset.replicate k 2 + c_ext) := by
  induction k with
  | zero => simpa [Function.update_eq_self] using h
  | succ k ih =>
    have h1 := facesState_add_loop2 ih i₀ t₀ hit
    have hF : Function.update (Function.update F t₀ (F t₀ + k)) t₀
        (Function.update F t₀ (F t₀ + k) t₀ + 1) = Function.update F t₀ (F t₀ + (k + 1)) := by
      simp [Function.update_self, Function.update_idem, add_assoc]
    have hbw : Function.update (Function.update bw i₀ (bw i₀ + 2 * k)) i₀
        (Function.update bw i₀ (bw i₀ + 2 * k) i₀ + 2) = Function.update bw i₀ (bw i₀ + 2 * (k + 1)) := by
      rw [Function.update_self, Function.update_idem,
        show bw i₀ + 2 * k + 2 = bw i₀ + 2 * (k + 1) by omega]
    have hrep : ({2} : Multiset ℕ) + (Multiset.replicate k 2 + c_ext) =
        Multiset.replicate (k + 1) 2 + c_ext := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    rw [hF, hbw, hrep] at h1
    exact facesState_cast (by omega) h1

private lemma ofFn_update_add_k {n : ℕ} (f : Fin n → ℕ) (i₀ : Fin n) (k : ℕ) :
    (List.ofFn (Function.update f i₀ (f i₀ + k)) : Multiset ℕ) + {f i₀} =
    (List.ofFn f : Multiset ℕ) + {f i₀ + k} := by
  induction k with
  | zero => simp [Function.update_eq_self]
  | succ k ih =>
    have hstep := ofFn_update_add_one (Function.update f i₀ (f i₀ + k)) i₀
    simp only [Function.update_self, Function.update_idem] at hstep
    have h1 : (List.ofFn (Function.update f i₀ (f i₀ + (k + 1))) : Multiset ℕ) + {f i₀} + {f i₀ + k} =
        ((List.ofFn f : Multiset ℕ) + {f i₀ + (k + 1)}) + {f i₀ + k} := by
      calc (List.ofFn (Function.update f i₀ (f i₀ + (k + 1))) : Multiset ℕ) + {f i₀} + {f i₀ + k}
          = ((List.ofFn (Function.update f i₀ (f i₀ + k + 1)) : Multiset ℕ) + {f i₀ + k}) + {f i₀} := by
              rw [show f i₀ + (k + 1) = f i₀ + k + 1 by omega]; abel
        _ = ((List.ofFn (Function.update f i₀ (f i₀ + k)) : Multiset ℕ) + {f i₀ + k + 1}) + {f i₀} := by
              rw [hstep]
        _ = ((List.ofFn (Function.update f i₀ (f i₀ + k)) : Multiset ℕ) + {f i₀}) + {f i₀ + (k + 1)} := by
              rw [show f i₀ + k + 1 = f i₀ + (k + 1) by omega]; abel
        _ = ((List.ofFn f : Multiset ℕ) + {f i₀ + k}) + {f i₀ + (k + 1)} := by rw [ih]
        _ = ((List.ofFn f : Multiset ℕ) + {f i₀ + (k + 1)}) + {f i₀ + k} := by abel
    exact add_right_cancel h1

private lemma facesState_glue_multiTree_W {r d₁ d₂ s nb nc e k₂ : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext B C : Multiset ℕ}
    (hk₂ : (e ::ₘ B).card + C.card - 1 = k₂)
    (h1 : HasFacesState r d₁ s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀)
    (h2 : HasMultiTree d₂ (e ::ₘ B) C) :
    HasFacesState r (d₁ + d₂) (s + (d₂ - k₂)) nb nc
      (Function.update F t₀ (F t₀ + k₂))
      (Function.update bw i₀ (bw i₀ + e)) bc
      wTouch cTouch adj (b_ext + B) (c_ext + C) := by
  rcases h1 with ⟨x₁, y₁, z₁, G, W, C₁, hxyz₁, htr₁, hfx₁, hG, hGd, hW, hWd, hC, hCd,
    hfy₁, hfz₁, hwt, hct, hadj⟩
  rcases hwt i₀ t₀ hit with ⟨u₁, hWu₁, hGu₁⟩
  rcases h2 with ⟨x₂, y₂, z₂, g₂, hxyz₂, htr₂, hgoL₂, hfx₂, hfy₂, hfz₂, hyf₂, _⟩
  rw [hk₂] at hgoL₂ hfx₂
  have he_mem : e ∈ fullCycleType y₂ := by rw [hfy₂]; exact Multiset.mem_cons_self _ _
  rcases exists_mem_oL_of_mem_fullCycleType he_mem with ⟨u₂0, hu₂0⟩
  rcases hyf₂ u₂0 with ⟨u₂, hyu₂_sc, hxu₂_sc⟩
  have hyu₂ : oL y₂ u₂ = e := by rw [← oL_of_sameCycle hyu₂_sc, hu₂0]
  have hxu₂ : oL x₂ (y₂ u₂) = k₂ := by rw [← oL_of_sameCycle hxu₂_sc, hgoL₂]
  let i₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl u₁)
  let i₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr u₂)
  let j₁ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inl (y₁ u₁))
  let j₂ : Fin (d₁ + d₂) := finSumFinEquiv (Sum.inr (y₂ u₂))
  let x' := permSum x₁ x₂ * swap j₁ j₂
  let y' := permSum y₁ y₂ * swap i₁ i₂
  let z' := permSum z₁ z₂
  have hxyz' : x' * y' * z' = 1 := permSum_glue_alg hxyz₁ hxyz₂ u₁ u₂
  have htr' : Transitive x' y' z' := permSum_glue_transitive hxyz₁ hxyz₂ htr₁ htr₂ u₁ u₂
  have hny : ¬ (permSum y₁ y₂).SameCycle i₁ i₂ := permSum_not_sameCycle_lr y₁ y₂ u₁ u₂
  have hnx : ¬ (permSum x₁ x₂).SameCycle j₁ j₂ := permSum_not_sameCycle_lr x₁ x₂ (y₁ u₁) (y₂ u₂)
  have hxu₁ : oL x₁ (y₁ u₁) = F t₀ := by rw [← oL_of_sameCycle hGu₁, hG t₀]
  have hyu₁ : oL y₁ u₁ = bw i₀ := by rw [← oL_of_sameCycle hWu₁, hW i₀]
  have hfx_new : fullCycleType x' =
      (List.ofFn (Function.update F t₀ (F t₀ + k₂)) : Multiset ℕ) +
      Multiset.replicate (s + (d₂ - k₂)) 1 := by
    have hm := fullCycleType_mul_swap (permSum x₁ x₂) hnx
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfx₁, hfx₂, hxu₁, hxu₂] at hm
    have hupd := ofFn_update_add_k F t₀ k₂
    have hcancel : fullCycleType x' + ({F t₀} + {k₂}) =
        ((List.ofFn (Function.update F t₀ (F t₀ + k₂)) : Multiset ℕ) +
          Multiset.replicate (s + (d₂ - k₂)) 1) + ({F t₀} + {k₂}) := by
      calc fullCycleType x' + ({F t₀} + {k₂})
          = fullCycleType x' + {F t₀, k₂} := rfl
        _ = ((List.ofFn F : Multiset ℕ) + Multiset.replicate s 1) +
            (k₂ ::ₘ Multiset.replicate (d₂ - k₂) 1) + {F t₀ + k₂} := hm
        _ = ((List.ofFn F : Multiset ℕ) + {F t₀ + k₂}) +
            (Multiset.replicate s 1 + Multiset.replicate (d₂ - k₂) 1) + {k₂} := by
              simp only [← Multiset.singleton_add]; abel
        _ = ((List.ofFn (Function.update F t₀ (F t₀ + k₂)) : Multiset ℕ) + {F t₀}) +
            Multiset.replicate (s + (d₂ - k₂)) 1 + {k₂} := by
              rw [← hupd, ← Multiset.replicate_add]
        _ = ((List.ofFn (Function.update F t₀ (F t₀ + k₂)) : Multiset ℕ) +
            Multiset.replicate (s + (d₂ - k₂)) 1) + ({F t₀} + {k₂}) := by abel
    exact add_right_cancel hcancel
  have hfy_new : fullCycleType y' =
      (List.ofFn (Function.update bw i₀ (bw i₀ + e)) : Multiset ℕ) + (b_ext + B) := by
    have hm := fullCycleType_mul_swap (permSum y₁ y₂) hny
    rw [permSum_fullCycleType, permSum_oL_inl, permSum_oL_inr, hfy₁, hfy₂, hyu₁, hyu₂] at hm
    have hupd := ofFn_update_add_k bw i₀ e
    have hcancel : fullCycleType y' + ({bw i₀} + {e}) =
        ((List.ofFn (Function.update bw i₀ (bw i₀ + e)) : Multiset ℕ) + (b_ext + B)) + ({bw i₀} + {e}) := by
      calc fullCycleType y' + ({bw i₀} + {e})
          = fullCycleType y' + {bw i₀, e} := rfl
        _ = ((List.ofFn bw : Multiset ℕ) + b_ext) + (e ::ₘ B) + {bw i₀ + e} := hm
        _ = ((List.ofFn bw : Multiset ℕ) + {bw i₀ + e}) + (b_ext + B) + {e} := by
              simp only [← Multiset.singleton_add]; abel
        _ = ((List.ofFn (Function.update bw i₀ (bw i₀ + e)) : Multiset ℕ) + {bw i₀}) +
            (b_ext + B) + {e} := by rw [← hupd]
        _ = _ := by abel
    exact add_right_cancel hcancel
  have hfz_new : fullCycleType z' = (List.ofFn bc : Multiset ℕ) + (c_ext + C) := by
    rw [show z' = permSum z₁ z₂ from rfl, permSum_fullCycleType, hfz₁, hfz₂, add_assoc]
  have hx'_inl_iff : ∀ a b : Fin d₁,
      x'.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔ x₁.SameCycle a b := by
    intro a b
    by_cases ha : x₁.SameCycle (y₁ u₁) a
    · have h1 : (permSum x₁ x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl a)) :=
        (permSum_sameCycle_inl x₁ x₂ (y₁ u₁) a).mpr ha
      have hsc1 : x'.SameCycle j₁ (finSumFinEquiv (Sum.inl a)) :=
        (sameCycle_mul_swap (permSum x₁ x₂) hnx _).mpr (Or.inl h1)
      constructor
      · intro hsc
        rcases (sameCycle_mul_swap (permSum x₁ x₂) hnx _).mp (hsc1.trans hsc) with hbl | hbr
        · exact ha.symm.trans ((permSum_sameCycle_inl x₁ x₂ (y₁ u₁) b).mp hbl)
        · exact absurd hbr.symm (permSum_not_sameCycle_lr x₁ x₂ b (y₂ u₂))
      · intro hab
        have h2 : (permSum x₁ x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl b)) :=
          (permSum_sameCycle_inl x₁ x₂ (y₁ u₁) b).mpr (ha.trans hab)
        exact hsc1.symm.trans ((sameCycle_mul_swap (permSum x₁ x₂) hnx _).mpr (Or.inl h2))
    · have hna : ¬ (permSum x₁ x₂).SameCycle j₁ (finSumFinEquiv (Sum.inl a)) :=
        fun h => ha ((permSum_sameCycle_inl x₁ x₂ (y₁ u₁) a).mp h)
      have hnb : ¬ (permSum x₁ x₂).SameCycle j₂ (finSumFinEquiv (Sum.inl a)) :=
        fun h => permSum_not_sameCycle_lr x₁ x₂ a (y₂ u₂) h.symm
      rw [sameCycle_mul_swap_other (permSum x₁ x₂) hna hnb, permSum_sameCycle_inl]
  have hy'_inl_iff : ∀ a b : Fin d₁,
      y'.SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b)) ↔ y₁.SameCycle a b := by
    intro a b
    by_cases ha : y₁.SameCycle u₁ a
    · have h1 : (permSum y₁ y₂).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
        (permSum_sameCycle_inl y₁ y₂ u₁ a).mpr ha
      have hsc1 : y'.SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
        (sameCycle_mul_swap (permSum y₁ y₂) hny _).mpr (Or.inl h1)
      constructor
      · intro hsc
        rcases (sameCycle_mul_swap (permSum y₁ y₂) hny _).mp (hsc1.trans hsc) with hbl | hbr
        · exact ha.symm.trans ((permSum_sameCycle_inl y₁ y₂ u₁ b).mp hbl)
        · exact absurd hbr.symm (permSum_not_sameCycle_lr y₁ y₂ b u₂)
      · intro hab
        have h2 : (permSum y₁ y₂).SameCycle i₁ (finSumFinEquiv (Sum.inl b)) :=
          (permSum_sameCycle_inl y₁ y₂ u₁ b).mpr (ha.trans hab)
        exact hsc1.symm.trans ((sameCycle_mul_swap (permSum y₁ y₂) hny _).mpr (Or.inl h2))
    · have hna : ¬ (permSum y₁ y₂).SameCycle i₁ (finSumFinEquiv (Sum.inl a)) :=
        fun h => ha ((permSum_sameCycle_inl y₁ y₂ u₁ a).mp h)
      have hnb : ¬ (permSum y₁ y₂).SameCycle i₂ (finSumFinEquiv (Sum.inl a)) :=
        fun h => permSum_not_sameCycle_lr y₁ y₂ a u₂ h.symm
      rw [sameCycle_mul_swap_other (permSum y₁ y₂) hna hnb, permSum_sameCycle_inl]
  let G' : Fin r → Fin (d₁ + d₂) := fun t => finSumFinEquiv (Sum.inl (G t))
  let W' : Fin nb → Fin (d₁ + d₂) := fun i => finSumFinEquiv (Sum.inl (W i))
  let C' : Fin nc → Fin (d₁ + d₂) := fun j => finSumFinEquiv (Sum.inl (C₁ j))
  have hy'_touch : ∀ t : Fin r, ∀ v : Fin d₁,
      x₁.SameCycle (G t) (y₁ v) → x'.SameCycle (G' t) (y' (finSumFinEquiv (Sum.inl v))) := by
    intro t v hv
    by_cases hvu : v = u₁
    · subst hvu
      have ht_eq : t = t₀ := by
        by_contra hne; exact hGd t₀ t (Ne.symm hne) (hGu₁.trans hv.symm)
      subst ht_eq
      have hy_val : y' (finSumFinEquiv (Sum.inl v)) = j₂ := by
        simp only [y', Perm.mul_apply, i₁, i₂, j₂, swap_apply_left, permSum_inr]
      rw [hy_val]
      have h1 : x'.SameCycle (G' t) j₁ := (hx'_inl_iff (G t) (y₁ v)).mpr hv
      have h2 : x'.SameCycle j₁ j₂ :=
        (sameCycle_mul_swap (permSum x₁ x₂) hnx j₂).mpr (Or.inr (SameCycle.refl _ _))
      exact h1.trans h2
    · have hne1 : finSumFinEquiv (Sum.inl v : Fin d₁ ⊕ Fin d₂) ≠ i₁ := fun h =>
        hvu (Sum.inl.inj (finSumFinEquiv.injective h))
      have hne2 : finSumFinEquiv (Sum.inl v : Fin d₁ ⊕ Fin d₂) ≠ i₂ := fun h =>
        Sum.inl_ne_inr (finSumFinEquiv.injective h)
      have hy_val : y' (finSumFinEquiv (Sum.inl v)) = finSumFinEquiv (Sum.inl (y₁ v)) := by
        simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, permSum_inl]
      rw [hy_val]
      exact (hx'_inl_iff (G t) (y₁ v)).mpr hv
  refine ⟨x', y', z', G', W', C', hxyz', htr', hfx_new, ?_, ?_, ?_, ?_, ?_, ?_,
    hfy_new, hfz_new, ?_, ?_, ?_⟩
  · intro t
    by_cases ht : t = t₀
    · subst ht; simp only [Function.update_self]
      have hsc : x'.SameCycle j₁ (G' t) := (hx'_inl_iff (y₁ u₁) (G t)).mpr hGu₁.symm
      rw [← oL_of_sameCycle hsc, oL_mul_swap_left (permSum x₁ x₂) hnx,
        permSum_oL_inl, permSum_oL_inr, hxu₁, hxu₂]
    · simp only [Function.update_of_ne ht]
      have hna : ¬ (permSum x₁ x₂).SameCycle j₁ (G' t) := fun h =>
        hGd t₀ t (Ne.symm ht) (hGu₁.trans ((permSum_sameCycle_inl x₁ x₂ _ _).mp h))
      have hnb : ¬ (permSum x₁ x₂).SameCycle j₂ (G' t) := fun h =>
        permSum_not_sameCycle_lr x₁ x₂ (G t) (y₂ u₂) h.symm
      rw [oL_mul_swap_other (permSum x₁ x₂) hna hnb, permSum_oL_inl, hG t]
  · intro t₁ t₂ hne hsc; exact hGd t₁ t₂ hne ((hx'_inl_iff _ _).mp hsc)
  · intro i
    by_cases hi : i = i₀
    · subst hi; simp only [Function.update_self]
      have hsc : y'.SameCycle i₁ (W' i) := (hy'_inl_iff u₁ (W i)).mpr hWu₁.symm
      rw [← oL_of_sameCycle hsc, oL_mul_swap_left (permSum y₁ y₂) hny,
        permSum_oL_inl, permSum_oL_inr, hyu₁, hyu₂]
    · simp only [Function.update_of_ne hi]
      have hna : ¬ (permSum y₁ y₂).SameCycle i₁ (W' i) := fun h =>
        hWd i₀ i (Ne.symm hi) (hWu₁.trans ((permSum_sameCycle_inl y₁ y₂ _ _).mp h))
      have hnb : ¬ (permSum y₁ y₂).SameCycle i₂ (W' i) := fun h =>
        permSum_not_sameCycle_lr y₁ y₂ (W i) u₂ h.symm
      rw [oL_mul_swap_other (permSum y₁ y₂) hna hnb, permSum_oL_inl, hW i]
  · intro i₁' i₂' hne hsc; exact hWd i₁' i₂' hne ((hy'_inl_iff _ _).mp hsc)
  · intro j; rw [show z' = permSum z₁ z₂ from rfl, permSum_oL_inl, hC j]
  · intro j₁' j₂' hne hsc
    exact hCd j₁' j₂' hne ((permSum_sameCycle_inl z₁ z₂ _ _).mp hsc)
  · intro i t ht
    rcases hwt i t ht with ⟨v, hWv, hgv⟩
    exact ⟨finSumFinEquiv (Sum.inl v), (hy'_inl_iff _ _).mpr hWv, hy'_touch t v hgv⟩
  · intro j t ht
    rcases hct j t ht with ⟨v, hCv, hgv⟩
    exact ⟨finSumFinEquiv (Sum.inl v), (permSum_sameCycle_inl z₁ z₂ _ _).mpr hCv, hy'_touch t v hgv⟩
  · intro i j hij
    rcases hadj i j hij with ⟨v, hWv, hCv⟩
    exact ⟨finSumFinEquiv (Sum.inl v), (hy'_inl_iff _ _).mpr hWv,
      (permSum_sameCycle_inl z₁ z₂ _ _).mpr hCv⟩

private lemma facesState_glue_multiTree_C {r d₁ d₂ s nb nc e k₂ : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext B C : Multiset ℕ}
    (hk₂ : B.card + (e ::ₘ C).card - 1 = k₂)
    (h1 : HasFacesState r d₁ s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (j₀ : Fin nc) (t₀ : Fin r) (hjt : cTouch j₀ t₀)
    (h2 : HasMultiTree d₂ B (e ::ₘ C)) :
    HasFacesState r (d₁ + d₂) (s + (d₂ - k₂)) nb nc
      (Function.update F t₀ (F t₀ + k₂))
      bw (Function.update bc j₀ (bc j₀ + e))
      wTouch cTouch adj (b_ext + B) (c_ext + C) :=
  facesState_symm_bc (facesState_glue_multiTree_W (by rw [add_comm]; exact hk₂)
    (facesState_symm_bc h1) j₀ t₀ hjt (multiTree_symm h2))

private lemma facesState_grow_forest_face (m : ℕ) :
    ∀ {r d s nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
      (t₀ : Fin r) (eb : Fin nb → ℕ) (ec : Fin nc → ℕ) (B_in C_in : Multiset ℕ),
      HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ i, 0 < eb i → wTouch i t₀) →
      (∀ j, 0 < ec j → cTouch j t₀) →
      B_in.card + C_in.card = m →
      (∀ x ∈ B_in, 0 < x) → (∀ y ∈ C_in, 0 < y) →
      (∑ i, eb i) + B_in.sum = m →
      (∑ j, ec j) + C_in.sum = m →
      (0 < m → 1 ≤ (∑ i, eb i) + (∑ j, ec j)) →
      ∃ (nb' nc' : ℕ) (hnb : nb ≤ nb') (hnc : nc ≤ nc')
        (bw' : Fin nb' → ℕ) (bc' : Fin nc' → ℕ)
        (wTouch' : Fin nb' → Fin r → Prop) (cTouch' : Fin nc' → Fin r → Prop)
        (adj' : Fin nb' → Fin nc' → Prop),
        (∀ i : Fin nb, bw' (Fin.castLE hnb i) = bw i + eb i) ∧
        (∀ j : Fin nc, bc' (Fin.castLE hnc j) = bc j + ec j) ∧
        (List.ofFn bw' : Multiset ℕ) = (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in ∧
        (List.ofFn bc' : Multiset ℕ) = (List.ofFn (fun j => bc j + ec j) : Multiset ℕ) + C_in ∧
        (∀ i : Fin nb, ∀ t, wTouch i t → wTouch' (Fin.castLE hnb i) t) ∧
        (∀ j : Fin nc, ∀ t, cTouch j t → cTouch' (Fin.castLE hnc j) t) ∧
        (∀ i : Fin nb', nb ≤ i.val → wTouch' i t₀) ∧
        (∀ j : Fin nc', nc ≤ j.val → cTouch' j t₀) ∧
        (∀ i : Fin nb, ∀ j : Fin nc, adj i j → adj' (Fin.castLE hnb i) (Fin.castLE hnc j)) ∧
        HasFacesState r (d + m) s nb' nc' (Function.update F t₀ (F t₀ + m))
          bw' bc' wTouch' cTouch' adj' b_ext c_ext := by
  induction m with
  | zero =>
    intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext t₀ eb ec B_in C_in
      hstate _ _ hcard _ _ hsb hsc _
    have hB0 : B_in = 0 := Multiset.card_eq_zero.mp (by clear * - hcard; omega)
    have hC0 : C_in = 0 := Multiset.card_eq_zero.mp (by clear * - hcard; omega)
    subst hB0 hC0
    simp only [Multiset.sum_zero, add_zero] at hsb hsc
    have heb0 : ∀ i, eb i = 0 := fun i => (Finset.sum_eq_zero_iff.mp hsb) i (Finset.mem_univ i)
    have hec0 : ∀ j, ec j = 0 := fun j => (Finset.sum_eq_zero_iff.mp hsc) j (Finset.mem_univ j)
    refine ⟨nb, nc, le_rfl, le_rfl, bw, bc, wTouch, cTouch, adj,
      fun i => by simp [heb0 i], fun j => by simp [hec0 j],
      by simp [heb0], by simp [hec0],
      fun _ _ h => h, fun _ _ h => h,
      fun i hi => absurd hi (not_le_of_gt i.isLt),
      fun j hj => absurd hj (not_le_of_gt j.isLt),
      fun _ _ h => h, by simpa [Function.update_eq_self] using hstate⟩
  | succ m ih =>
    intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext t₀ eb ec B_in C_in
      hstate hwt_eb hct_ec hcard hBpos hCpos hsb hsc hroot
    have hroot1 : 1 ≤ (∑ i, eb i) + (∑ j, ec j) := hroot (Nat.succ_pos m)
    have h1_mem : 1 ∈ C_in ∨ 1 ∈ B_in := by
      by_contra hnone; push Not at hnone
      have hB2 : ∀ x ∈ B_in, 2 ≤ x := fun x hx => by
        have hxp := hBpos x hx; have hx1 : x ≠ 1 := fun h => hnone.2 (h ▸ hx); clear * - hxp hx1; omega
      have hC2 : ∀ y ∈ C_in, 2 ≤ y := fun y hy => by
        have hyp := hCpos y hy; have hy1 : y ≠ 1 := fun h => hnone.1 (h ▸ hy); clear * - hyp hy1; omega
      have hBs := multiset_sum_ge_mul_card hB2
      have hCs := multiset_sum_ge_mul_card hC2
      clear * - hcard hsb hsc hroot1 hBs hCs; omega
    -- Core asymmetric step: given `1 ∈ C_in`, peel it last via `facesState_add_black_leaf`!
    have hstep_C1 : ∀ {r d s nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
        {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
        {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
        (t₀ : Fin r) (eb : Fin nb → ℕ) (ec : Fin nc → ℕ) (B_in C_in : Multiset ℕ),
        HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
        (∀ i, 0 < eb i → wTouch i t₀) → (∀ j, 0 < ec j → cTouch j t₀) →
        B_in.card + C_in.card = m + 1 →
        (∀ x ∈ B_in, 0 < x) → (∀ y ∈ C_in, 0 < y) →
        (∑ i, eb i) + B_in.sum = m + 1 → (∑ j, ec j) + C_in.sum = m + 1 →
        1 ≤ (∑ i, eb i) + (∑ j, ec j) → 1 ∈ C_in →
        ∃ (nb' nc' : ℕ) (hnb : nb ≤ nb') (hnc : nc ≤ nc')
          (bw' : Fin nb' → ℕ) (bc' : Fin nc' → ℕ)
          (wTouch' : Fin nb' → Fin r → Prop) (cTouch' : Fin nc' → Fin r → Prop)
          (adj' : Fin nb' → Fin nc' → Prop),
          (∀ i : Fin nb, bw' (Fin.castLE hnb i) = bw i + eb i) ∧
          (∀ j : Fin nc, bc' (Fin.castLE hnc j) = bc j + ec j) ∧
          (List.ofFn bw' : Multiset ℕ) = (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in ∧
          (List.ofFn bc' : Multiset ℕ) = (List.ofFn (fun j => bc j + ec j) : Multiset ℕ) + C_in ∧
          (∀ i : Fin nb, ∀ t, wTouch i t → wTouch' (Fin.castLE hnb i) t) ∧
          (∀ j : Fin nc, ∀ t, cTouch j t → cTouch' (Fin.castLE hnc j) t) ∧
          (∀ i : Fin nb', nb ≤ i.val → wTouch' i t₀) ∧
          (∀ j : Fin nc', nc ≤ j.val → cTouch' j t₀) ∧
          (∀ i : Fin nb, ∀ j : Fin nc, adj i j → adj' (Fin.castLE hnb i) (Fin.castLE hnc j)) ∧
          HasFacesState r (d + (m + 1)) s nb' nc' (Function.update F t₀ (F t₀ + (m + 1)))
            bw' bc' wTouch' cTouch' adj' b_ext c_ext := by
      intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext t₀ eb ec B_in C_in
        hstate hwt_eb hct_ec hcard hBpos hCpos hsb hsc hroot1 h1C
      set C_in' := C_in.erase 1
      have hC_eq : C_in = 1 ::ₘ C_in' := (Multiset.cons_erase h1C).symm
      have hC_card : C_in'.card + 1 = C_in.card := by
        have := congrArg Multiset.card hC_eq; simp only [Multiset.card_cons] at this; omega
      have hC_sum : C_in'.sum + 1 = C_in.sum := by
        have := congrArg Multiset.sum hC_eq; simp only [Multiset.sum_cons] at this; omega
      have hC'_pos : ∀ y ∈ C_in', 0 < y := fun y hy => hCpos y (Multiset.mem_of_mem_erase hy)
      by_cases hm0 : m = 0
      · subst hm0
        have hB0 : B_in = 0 := Multiset.card_eq_zero.mp (by clear * - hcard hC_card; omega)
        have hC'0 : C_in' = 0 := Multiset.card_eq_zero.mp (by clear * - hcard hC_card; omega)
        have hC_sing : C_in = {1} := by rw [hC_eq, hC'0]; rfl
        have hsb1 : ∑ i, eb i = 1 := by rw [hB0, Multiset.sum_zero, add_zero] at hsb; exact hsb
        have hsc0 : ∑ j, ec j = 0 := by rw [hC_sing, Multiset.sum_singleton] at hsc; clear * - hsc; omega
        have hec0 : ∀ j, ec j = 0 := fun j => (Finset.sum_eq_zero_iff.mp hsc0) j (Finset.mem_univ j)
        rcases fin_exists_pos_of_sum_pos (by omega : 1 ≤ ∑ i, eb i) with ⟨i₀, hi₀⟩
        have hupd_sum := fin_update_sub_one_sum eb i₀ hi₀
        have hupd0 : ∀ i, Function.update eb i₀ (eb i₀ - 1) i = 0 := fun i =>
          (Finset.sum_eq_zero_iff.mp (by clear * - hsb1 hupd_sum; omega)) i (Finset.mem_univ i)
        have heb_eq : ∀ i, bw i + eb i = Function.update bw i₀ (bw i₀ + 1) i := by
          intro i
          by_cases hi : i = i₀
          · subst hi; have h1 := hupd0 i; rw [Function.update_self] at h1
            rw [Function.update_self]; clear * - hi₀ h1; omega
          · have h1 := hupd0 i; rw [Function.update_of_ne hi] at h1
            rw [Function.update_of_ne hi]; clear * - h1; omega
        have hstep := facesState_add_black_leaf hstate i₀ t₀ (hwt_eb i₀ (by omega))
        refine ⟨nb, nc + 1, le_rfl, Nat.le_succ nc,
          Function.update bw i₀ (bw i₀ + 1), Fin.snoc bc 1,
          wTouch, Fin.snoc cTouch (fun t => t = t₀),
          fun i j => j.lastCases (i = i₀) (fun j0 => adj i j0),
          fun i => (heb_eq i).symm,
          fun j => by
            have hcast : Fin.castLE (Nat.le_succ nc) j = Fin.castSucc j := Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc, hec0 j, add_zero],
          by rw [hB0, add_zero]; congr 1; apply List.ext_getElem <;> simp [heb_eq],
          by rw [ofFn_snoc_multiset, hC_sing]; congr 2; apply List.ext_getElem <;> simp [hec0],
          fun _ _ h => h,
          fun j t hj => by
            have hcast : Fin.castLE (Nat.le_succ nc) j = Fin.castSucc j := Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc]; exact hj,
          fun i hi => absurd hi (not_le_of_gt i.isLt),
          fun j hj => by
            have hj_eq : j = Fin.last nc := Fin.ext (by simp only [Fin.val_last]; have := j.isLt; omega)
            subst hj_eq; simp,
          fun i j hij => by
            dsimp only
            have hcast : Fin.castLE (Nat.le_succ nc) j = Fin.castSucc j := Fin.ext rfl
            rw [hcast, Fin.lastCases_castSucc]; exact hij,
          hstep⟩
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        by_cases hcaseB : 1 ≤ ∑ i, eb i ∧ 2 ≤ (∑ i, eb i) + (∑ j, ec j)
        · rcases fin_exists_pos_of_sum_pos hcaseB.1 with ⟨i₀, hi₀⟩
          set eb' := Function.update eb i₀ (eb i₀ - 1)
          have hsum_eb' : (∑ i, eb' i) + 1 = ∑ i, eb i := fin_update_sub_one_sum eb i₀ hi₀
          have hwt_eb' : ∀ i, 0 < eb' i → wTouch i t₀ := fun i hi => by
            by_cases heq : i = i₀
            · subst heq; exact hwt_eb i (by omega)
            · simp only [eb', Function.update_of_ne heq] at hi; exact hwt_eb i hi
          rcases ih t₀ eb' ec B_in C_in' hstate hwt_eb' hct_ec
              (by clear * - hcard hC_card; omega) hBpos hC'_pos
              (by clear * - hsb hsum_eb'; omega) (by clear * - hsc hC_sum; omega)
              (fun _ => by clear * - hcaseB hsum_eb'; omega) with
            ⟨nb', nc', hnb, hnc, bw', bc', wTouch', cTouch', adj',
              hbw', hbc', hlistB', hlistC', hwt_p, hct_p, hwt_new, hct_new, hadj_p, hstate'⟩
          set i₁ : Fin nb' := Fin.castLE hnb i₀
          have hstep := facesState_add_black_leaf hstate' i₁ t₀
            (hwt_p i₀ t₀ (hwt_eb i₀ (by omega)))
          have hF_upd : Function.update (Function.update F t₀ (F t₀ + m)) t₀
              (Function.update F t₀ (F t₀ + m) t₀ + 1) = Function.update F t₀ (F t₀ + (m + 1)) := by
            simp [Function.update_self, Function.update_idem, add_assoc]
          rw [hF_upd] at hstep
          have hbw'_i1 : bw' i₁ = bw i₀ + (eb i₀ - 1) := by
            rw [hbw' i₀]; simp only [eb', Function.update_self]
          have hfun_eq : (fun i => bw i + eb i) =
              Function.update (fun i => bw i + eb' i) i₀ ((bw i₀ + eb' i₀) + 1) := by
            funext i
            by_cases hi : i = i₀
            · subst hi; simp only [eb', Function.update_self]; clear * - hi₀; omega
            · simp only [eb', Function.update_of_ne hi]
          refine ⟨nb', nc' + 1, hnb, Nat.le_succ_of_le hnc,
            Function.update bw' i₁ (bw' i₁ + 1), Fin.snoc bc' 1,
            wTouch', Fin.snoc cTouch' (fun t => t = t₀),
            fun i j => j.lastCases (i = i₁) (fun j0 => adj' i j0),
            ?_, ?_, ?_, ?_, hwt_p, ?_, hwt_new, ?_, ?_, facesState_cast (by omega) hstep⟩
          · intro i
            by_cases hi : i = i₀
            · subst hi; rw [Function.update_self, hbw'_i1]; clear * - hi₀; omega
            · have hne : Fin.castLE hnb i ≠ i₁ := fun hc => hi (Fin.castLE_injective hnb hc)
              rw [Function.update_of_ne hne, hbw' i]; simp only [eb', Function.update_of_ne hi]
          · intro j
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc, hbc' j]
          · have hupd1 := ofFn_update_add_one bw' i₁
            have hupd2 := ofFn_update_add_one (fun i => bw i + eb' i) i₀
            have heq_val : bw' i₁ = bw i₀ + eb' i₀ := by
              rw [hbw'_i1]; simp only [eb', Function.update_self]
            have h1 : (List.ofFn (Function.update bw' i₁ (bw' i₁ + 1)) : Multiset ℕ) + {bw' i₁} =
                ((List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in) + {bw' i₁} := by
              rw [hupd1, hlistB', heq_val, hfun_eq]
              calc (List.ofFn (fun i => bw i + eb' i) : Multiset ℕ) + B_in + {bw i₀ + eb' i₀ + 1}
                  = ((List.ofFn (fun i => bw i + eb' i) : Multiset ℕ) + {bw i₀ + eb' i₀ + 1}) + B_in := by abel
                _ = ((List.ofFn (Function.update (fun i => bw i + eb' i) i₀ (bw i₀ + eb' i₀ + 1)) : Multiset ℕ) +
                    {bw i₀ + eb' i₀}) + B_in := by rw [← hupd2]
                _ = _ := by abel
            exact add_right_cancel h1
          · rw [ofFn_snoc_multiset, hlistC', hC_eq]; simp only [← Multiset.singleton_add]; abel
          · intro j t hj
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc]; exact hct_p j t hj
          · intro j hj
            induction j using Fin.lastCases with
            | last => simp
            | cast j0 => simp only [Fin.snoc_castSucc]; exact hct_new j0 hj
          · intro i j hij
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.lastCases_castSucc]; exact hadj_p i j hij
        · -- Subcase A: attach black leaf to an interior `x ∈ B_in` (`x ≥ 2`)!
          have hB_lt : B_in.card < B_in.sum := by
            have hsum_ec_le : ∑ j, ec j ≤ m := by
              have hC'_ge : C_in'.card ≤ C_in'.sum := by
                have := multiset_sum_ge_mul_card (m := 1) (fun y hy => hC'_pos y hy)
                simpa using this
              clear * - hcard hC_card hC_sum hsc hC'_ge; omega
            have hsum_eb_le : ∑ i, eb i ≤ 1 := by
              by_cases h0 : ∑ i, eb i = 0
              · omega
              · have : ¬ 2 ≤ (∑ i, eb i) + (∑ j, ec j) := fun h2 => hcaseB ⟨by omega, h2⟩
                clear * - this; omega
            have h1 : B_in.card ≤ m := by clear * - hcard hC_card; omega
            by_cases hC'0 : C_in'.card = 0
            · have hC'_empty : C_in' = 0 := Multiset.card_eq_zero.mp hC'0
              have hsc_eq : ∑ j, ec j = m := by
                rw [hC'_empty, Multiset.sum_zero] at hC_sum; clear * - hsc hC_sum; omega
              have heb0 : ∑ i, eb i = 0 := by
                by_contra hne
                exact hcaseB ⟨by omega, by clear * - hne hsc_eq hm_pos; omega⟩
              clear * - hsb heb0 hcard hC_card hC'0; omega
            · clear * - hcard hC_card hsb hsum_eb_le hC'0; omega
          rcases multiset_exists_ge_two_of_card_lt_sum hB_lt with ⟨x, hx_mem, hx2⟩
          set B_in' := (x - 1) ::ₘ B_in.erase x
          have hB_eq : B_in = x ::ₘ B_in.erase x := (Multiset.cons_erase hx_mem).symm
          have hB'_card : B_in'.card = B_in.card := by
            have := congrArg Multiset.card hB_eq; simp only [B_in', Multiset.card_cons] at this ⊢; omega
          have hB'_sum : B_in'.sum + 1 = B_in.sum := by
            have := congrArg Multiset.sum hB_eq; simp only [B_in', Multiset.sum_cons] at this ⊢; omega
          have hB'_pos : ∀ z ∈ B_in', 0 < z := fun z hz => by
            rcases Multiset.mem_cons.mp hz with rfl | hz'
            · omega
            · exact hBpos z (Multiset.mem_of_mem_erase hz')
          rcases ih t₀ eb ec B_in' C_in' hstate hwt_eb hct_ec
              (by clear * - hcard hB'_card hC_card; omega) hB'_pos hC'_pos
              (by clear * - hsb hB'_sum; omega) (by clear * - hsc hC_sum; omega)
              (fun _ => hroot1) with
            ⟨nb', nc', hnb, hnc, bw', bc', wTouch', cTouch', adj',
              hbw', hbc', hlistB', hlistC', hwt_p, hct_p, hwt_new, hct_new, hadj_p, hstate'⟩
          -- Find index `i₁ : Fin nb'` with `nb ≤ i₁.val` and `bw' i₁ = x - 1`!
          have hsplit_bw' := ofFn_split_multiset hnb bw'
          have hpref_eq : (List.ofFn (fun i : Fin nb => bw' (Fin.castLE hnb i)) : Multiset ℕ) =
              (List.ofFn (fun i : Fin nb => bw i + eb i) : Multiset ℕ) := by
            congr 1; apply List.ext_getElem <;> simp [hbw']
          have htail_eq :
              (List.ofFn (fun i : Fin (nb' - nb) => bw' ⟨nb + i.val, by omega⟩) : Multiset ℕ) = B_in' := by
            apply add_left_cancel (a := (List.ofFn (fun i : Fin nb => bw i + eb i) : Multiset ℕ))
            rw [← hlistB', hsplit_bw', hpref_eq]
          have hxm1_mem : x - 1 ∈ (List.ofFn (fun i : Fin (nb' - nb) => bw' ⟨nb + i.val, by omega⟩) : Multiset ℕ) := by
            rw [htail_eq]; exact Multiset.mem_cons_self _ _
          rw [Multiset.mem_coe, List.mem_ofFn] at hxm1_mem
          rcases hxm1_mem with ⟨k₁, hk₁⟩
          set i₁ : Fin nb' := ⟨nb + k₁.val, by omega⟩
          have hi₁_ge : nb ≤ i₁.val := Nat.le_add_right nb k₁.val
          have hi₁_val : bw' i₁ = x - 1 := hk₁
          have hstep := facesState_add_black_leaf hstate' i₁ t₀ (hwt_new i₁ hi₁_ge)
          have hF_upd : Function.update (Function.update F t₀ (F t₀ + m)) t₀
              (Function.update F t₀ (F t₀ + m) t₀ + 1) = Function.update F t₀ (F t₀ + (m + 1)) := by
            simp [Function.update_self, Function.update_idem, add_assoc]
          rw [hF_upd] at hstep
          refine ⟨nb', nc' + 1, hnb, Nat.le_succ_of_le hnc,
            Function.update bw' i₁ (bw' i₁ + 1), Fin.snoc bc' 1,
            wTouch', Fin.snoc cTouch' (fun t => t = t₀),
            fun i j => j.lastCases (i = i₁) (fun j0 => adj' i j0),
            ?_, ?_, ?_, ?_, hwt_p, ?_, hwt_new, ?_, ?_, facesState_cast (by omega) hstep⟩
          · intro i
            have hne : Fin.castLE hnb i ≠ i₁ := fun hc => by
              have hval := congrArg Fin.val hc; dsimp [i₁] at hval; have := i.isLt; omega
            rw [Function.update_of_ne hne, hbw' i]
          · intro j
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc, hbc' j]
          · have hupd1 := ofFn_update_add_one bw' i₁
            have hx_add : bw' i₁ + 1 = x := by rw [hi₁_val]; omega
            have h1 : (List.ofFn (Function.update bw' i₁ (bw' i₁ + 1)) : Multiset ℕ) + {bw' i₁} =
                ((List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in) + {bw' i₁} := by
              rw [hupd1, hlistB', hx_add, hi₁_val]
              calc (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in' + {x}
                  = (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) +
                    ((x - 1) ::ₘ B_in.erase x) + {x} := rfl
                _ = (List.ofFn (fun i => bw i + eb i) : Multiset ℕ) +
                    (x ::ₘ B_in.erase x) + {x - 1} := by simp only [← Multiset.singleton_add]; abel
                _ = ((List.ofFn (fun i => bw i + eb i) : Multiset ℕ) + B_in) + {x - 1} := by rw [← hB_eq]
            exact add_right_cancel h1
          · rw [ofFn_snoc_multiset, hlistC', hC_eq]; simp only [← Multiset.singleton_add]; abel
          · intro j t hj
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.snoc_castSucc]; exact hct_p j t hj
          · intro j hj
            induction j using Fin.lastCases with
            | last => simp
            | cast j0 => simp only [Fin.snoc_castSucc]; exact hct_new j0 hj
          · intro i j hij
            have hcast : Fin.castLE (Nat.le_succ_of_le hnc) j = Fin.castSucc (Fin.castLE hnc j) :=
              Fin.ext rfl
            rw [hcast, Fin.lastCases_castSucc]; exact hadj_p i j hij
    rcases h1_mem with h1C | h1B
    · exact hstep_C1 t₀ eb ec B_in C_in hstate hwt_eb hct_ec hcard hBpos hCpos hsb hsc hroot1 h1C
    · rcases hstep_C1 t₀ ec eb C_in B_in (facesState_symm_bc hstate) hct_ec hwt_eb
          (by rw [add_comm]; exact hcard) hCpos hBpos hsc hsb (by omega) h1B with
        ⟨nc', nb', hnc, hnb, bc', bw', cTouch', wTouch', adj',
          hbc', hbw', hlistC', hlistB', hct_p, hwt_p, hct_new, hwt_new, hadj_p, hstate'⟩
      exact ⟨nb', nc', hnb, hnc, bw', bc', wTouch', cTouch', fun i j => adj' j i,
        hbw', hbc', hlistB', hlistC', hwt_p, hct_p, hwt_new, hct_new,
        fun i j hij => hadj_p j i hij, facesState_symm_bc hstate'⟩

private lemma subdivide_edge_perm {d : ℕ} {x y z : Perm (Fin d)}
    (hxyz : x * y * z = 1) (htr : Transitive x y z)
    (u : Fin d) (hsep : ¬ x.SameCycle u (y u)) :
    let a : Fin (d + 2) := 0
    let b : Fin (d + 2) := 1
    let ι : Fin d → Fin (d + 2) := fun i => i.succ.succ
    let ext2 : Perm (Fin d) → Perm (Fin (d + 2)) := fun p => ext0 (ext0 p)
    let φ : Perm (Fin (d + 2)) := swap (ι u) a
    let x' : Perm (Fin (d + 2)) := ext2 x * swap (ι (y u)) b * swap (ι (x⁻¹ u)) a
    let y' : Perm (Fin (d + 2)) := ext2 y * swap a b
    let z' : Perm (Fin (d + 2)) := φ * ext2 z * φ * swap (ι u) b
    x' * y' * z' = 1 ∧ Transitive x' y' z' ∧
    fullCycleType x' + {oL x u, oL x (y u)} = fullCycleType x + {oL x u + 1, oL x (y u) + 1} ∧
    fullCycleType y' = fullCycleType y + {2} ∧
    fullCycleType z' = fullCycleType z + {2} ∧
    x'.SameCycle (ι u) a ∧ x'.SameCycle (ι (y u)) b ∧ ¬ x'.SameCycle a b ∧
    (∀ v : Fin d, x.SameCycle u v → oL x' (ι v) = oL x v + 1) ∧
    (∀ v : Fin d, x.SameCycle (y u) v → oL x' (ι v) = oL x v + 1) ∧
    (∀ v : Fin d, ¬ x.SameCycle u v → ¬ x.SameCycle (y u) v → oL x' (ι v) = oL x v) ∧
    (∀ v w : Fin d, x'.SameCycle (ι v) (ι w) ↔ x.SameCycle v w) ∧
    oL y' a = 2 ∧ y'.SameCycle a b ∧ y' a = b ∧ y' b = a ∧ (∀ v : Fin d, y' (ι v) = ι (y v)) ∧
    (∀ v : Fin d, oL y' (ι v) = oL y v ∧ ¬ y'.SameCycle a (ι v)) ∧
    (∀ v w : Fin d, y'.SameCycle (ι v) (ι w) ↔ y.SameCycle v w) ∧
    oL z' b = 2 ∧ z'.SameCycle b (ι u) ∧
    (∀ v : Fin d, oL z' (φ (ι v)) = oL z v ∧ ¬ z'.SameCycle b (φ (ι v))) ∧
    (∀ v w : Fin d, z'.SameCycle (φ (ι v)) (φ (ι w)) ↔ z.SameCycle v w) := by
  intro a b ι ext2 φ x' y' z'
  have hab : a ≠ b := Fin.ne_of_val_ne (by simp [a, b])
  have ha_ne : ∀ i : Fin d, a ≠ ι i := fun i => (Fin.succ_ne_zero _).symm
  have hb_ne : ∀ i : Fin d, b ≠ ι i := fun i hc =>
    Fin.succ_ne_zero i (Fin.succ_injective _ hc.symm)
  have hι_inj : Function.Injective ι := fun i j h => Fin.succ_injective _ (Fin.succ_injective _ h)
  have hext2_a : ∀ p : Perm (Fin d), ext2 p a = a := fun p => ext0_zero _
  have hext2_b : ∀ p : Perm (Fin d), ext2 p b = b := fun p => by
    change ext0 (ext0 p) (0 : Fin (d + 1)).succ = (0 : Fin (d + 1)).succ
    rw [ext0_succ, ext0_zero]
  have hext2_ι : ∀ (p : Perm (Fin d)) (i : Fin d), ext2 p (ι i) = ι (p i) := fun p i => by
    change ext0 (ext0 p) i.succ.succ = (p i).succ.succ
    rw [ext0_succ, ext0_succ]
  have hext2_sc : ∀ (p : Perm (Fin d)) (i j : Fin d),
      (ext2 p).SameCycle (ι i) (ι j) ↔ p.SameCycle i j := fun p i j => by
    change (ext0 (ext0 p)).SameCycle i.succ.succ j.succ.succ ↔ p.SameCycle i j
    rw [ext0_sameCycle_succ, ext0_sameCycle_succ]
  have hext2_not_a : ∀ (p : Perm (Fin d)) (i : Fin d), ¬ (ext2 p).SameCycle (ι i) a := fun p i =>
    ext0_not_sameCycle_zero (ext0 p) i.succ
  have hext2_not_b : ∀ (p : Perm (Fin d)) (i : Fin d), ¬ (ext2 p).SameCycle (ι i) b := fun p i hc => by
    have h1 : (ext0 p).SameCycle i.succ 0 := (ext0_sameCycle_succ (ext0 p) i.succ 0).mp hc
    exact ext0_not_sameCycle_zero p i h1
  have hext2_not_ab : ∀ p : Perm (Fin d), ¬ (ext2 p).SameCycle a b := fun p hc =>
    ext0_not_sameCycle_zero (ext0 p) 0 hc.symm
  have hext2_oL_ι : ∀ (p : Perm (Fin d)) (i : Fin d), oL (ext2 p) (ι i) = oL p i := fun p i => by
    change oL (ext0 (ext0 p)) i.succ.succ = oL p i
    rw [ext0_oL_succ, ext0_oL_succ]
  have hext2_oL_a : ∀ p : Perm (Fin d), oL (ext2 p) a = 1 := fun p => ext0_oL_zero _
  have hext2_oL_b : ∀ p : Perm (Fin d), oL (ext2 p) b = 1 := fun p => by
    change oL (ext0 (ext0 p)) (0 : Fin (d + 1)).succ = 1
    rw [ext0_oL_succ, ext0_oL_zero]
  have hext2_fct : ∀ p : Perm (Fin d), fullCycleType (ext2 p) = fullCycleType p + {1, 1} := fun p => by
    change fullCycleType (ext0 (ext0 p)) = fullCycleType p + {1, 1}
    rw [ext0_fullCycleType, ext0_fullCycleType, add_assoc]; rfl
  have hzu_ne : z u ≠ u := by
    intro hzu
    have h1 : x (y u) = u := by
      have := congrArg (fun p : Perm (Fin d) => p u) hxyz
      simp only [Perm.mul_apply, Perm.one_apply, hzu] at this
      exact this
    exact hsep ⟨-1, by rw [zpow_neg_one]; exact x.injective (by simp [h1])⟩
  have hxu_ne_yu : x⁻¹ u ≠ y u := fun heq => hsep ⟨-1, by simpa using heq⟩
  have hxyz_inv : ∀ i : Fin d, y (z i) = x⁻¹ i := fun i => by
    have h1 := congrArg (fun p : Perm (Fin d) => p i) hxyz
    simp only [Perm.mul_apply, Perm.one_apply] at h1
    exact x.injective (by simp [h1])
  have hxyz_eq : ∀ i : Fin d, x (y (z i)) = i := fun i => by
    have h1 := congrArg (fun p : Perm (Fin d) => p i) hxyz
    simpa [Perm.mul_apply] using h1
  -- 1. Verify `x' * y' * z' = 1` pointwise!
  have hmul' : x' * y' * z' = 1 := by
    ext v
    simp only [Perm.mul_apply, Perm.one_apply]
    by_cases hva : v = a
    · subst hva
      have hz_a : z' a = ι (z u) := by
        have hne1 : a ≠ ι u := ha_ne u
        have hne2 : a ≠ b := hab
        have hne3 : ι (z u) ≠ ι u := fun h => hzu_ne (hι_inj h)
        have hne4 : ι (z u) ≠ a := (ha_ne _).symm
        simp only [z', φ, Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2,
          swap_apply_right, hext2_ι, swap_apply_of_ne_of_ne hne3 hne4]
      have hy_zu : y' (ι (z u)) = ι (x⁻¹ u) := by
        simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne (ha_ne _).symm (hb_ne _).symm,
          hext2_ι, hxyz_inv]
      have hx_xinv : x' (ι (x⁻¹ u)) = a := by
        have hne1 : a ≠ ι (y u) := ha_ne _
        have hne2 : a ≠ b := hab
        simp only [x', Perm.mul_apply, swap_apply_left, swap_apply_of_ne_of_ne hne1 hne2, hext2_a]
      rw [hz_a, hy_zu, hx_xinv]
    · by_cases hvb : v = b
      · subst hvb
        have hz_b : z' b = ι u := by
          simp only [z', φ, Perm.mul_apply, swap_apply_right, swap_apply_left, hext2_a]
        have hy_u : y' (ι u) = ι (y u) := by
          simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne (ha_ne _).symm (hb_ne _).symm,
            hext2_ι]
        have hx_yu : x' (ι (y u)) = b := by
          have hne1 : ι (y u) ≠ ι (x⁻¹ u) := fun h => hxu_ne_yu (hι_inj h).symm
          have hne2 : ι (y u) ≠ a := (ha_ne _).symm
          simp only [x', Perm.mul_apply, swap_apply_of_ne_of_ne hne1 hne2, swap_apply_left, hext2_b]
        rw [hz_b, hy_u, hx_yu]
      · -- `v = ι i` for some `i : Fin d`
        obtain ⟨k1, rfl⟩ := Fin.exists_succ_eq.mpr hva
        have hk1_ne0 : k1 ≠ 0 := fun h => hvb (by rw [h]; rfl)
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk1_ne0
        have hv_eq : i.succ.succ = ι i := rfl
        rw [hv_eq]
        by_cases hiu : i = u
        · subst i
          have hz_u : z' (ι u) = b := by
            simp only [z', φ, Perm.mul_apply, swap_apply_left,
              swap_apply_of_ne_of_ne (hb_ne u) hab.symm, hext2_b]
          have hy_b : y' b = a := by
            simp only [y', Perm.mul_apply, swap_apply_right, hext2_a]
          have hx_a : x' a = ι u := by
            have hne1 : ι (x⁻¹ u) ≠ ι (y u) := fun h => hxu_ne_yu (hι_inj h)
            have hne2 : ι (x⁻¹ u) ≠ b := (hb_ne _).symm
            simp only [x', Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hne1 hne2,
              hext2_ι, perm_apply_inv]
          rw [hz_u, hy_b, hx_a]
        · by_cases hzi : z i = u
          · have hne_iu : ι i ≠ ι u := fun h => hiu (hι_inj h)
            have hz_i : z' (ι i) = a := by
              simp only [z', φ, Perm.mul_apply, swap_apply_of_ne_of_ne hne_iu (hb_ne i).symm,
                swap_apply_of_ne_of_ne hne_iu (ha_ne i).symm, hext2_ι, hzi, swap_apply_left]
            have hy_a : y' a = b := by simp only [y', Perm.mul_apply, swap_apply_left, hext2_b]
            have hx_b : x' b = ι i := by
              have hxyu : x (y u) = i := by rw [← hzi, hxyz_eq]
              simp only [x', Perm.mul_apply, swap_apply_of_ne_of_ne (hb_ne _) hab.symm,
                swap_apply_right, hext2_ι, hxyu]
            rw [hz_i, hy_a, hx_b]
          · have hne_iu : ι i ≠ ι u := fun h => hiu (hι_inj h)
            have hne_zu : ι (z i) ≠ ι u := fun h => hzi (hι_inj h)
            have hz_i : z' (ι i) = ι (z i) := by
              simp only [z', φ, Perm.mul_apply, swap_apply_of_ne_of_ne hne_iu (hb_ne i).symm,
                swap_apply_of_ne_of_ne hne_iu (ha_ne i).symm, hext2_ι,
                swap_apply_of_ne_of_ne hne_zu (ha_ne _).symm]
            have hy_zi : y' (ι (z i)) = ι (y (z i)) := by
              simp only [y', Perm.mul_apply, swap_apply_of_ne_of_ne (ha_ne _).symm (hb_ne _).symm,
                hext2_ι]
            have hne_xinv : ι (y (z i)) ≠ ι (x⁻¹ u) := fun h =>
              hiu (x⁻¹.injective (by rw [← hxyz_inv i]; exact hι_inj h))
            have hne_yu : ι (y (z i)) ≠ ι (y u) := fun h =>
              hzi (y.injective (hι_inj h))
            have hx_yzi : x' (ι (y (z i))) = ι i := by
              simp only [x', Perm.mul_apply, swap_apply_of_ne_of_ne hne_xinv (ha_ne _).symm,
                swap_apply_of_ne_of_ne hne_yu (hb_ne _).symm, hext2_ι, hxyz_eq]
            rw [hz_i, hy_zi, hx_yzi]
  -- 2. Verify `Transitive x' y' z'` via `y'` and `z'`!
  have htr' : Transitive x' y' z' := by
    rw [transitive_iff_yz hmul']
    have htr_yz := (transitive_iff_yz hxyz).mp htr
    let G := Subgroup.closure ({y', z'} : Set (Perm (Fin (d + 2))))
    have hyG : y' ∈ G := Subgroup.subset_closure (by simp)
    have hzG : z' ∈ G := Subgroup.subset_closure (by simp)
    have hy_ab : y' a = b := by simp [y', hext2_b]
    have hy_ba : y' b = a := by simp [y', hext2_a]
    have hz_bu : z' b = ι u := by simp [z', φ, hext2_a]
    have hz_ub : z' (ι u) = b := by
      simp [z', φ, swap_apply_of_ne_of_ne (hb_ne u) hab.symm, hext2_b]
    have hstep : ∀ i : Fin d,
        (∃ g ∈ G, g (ι i) = ι (y i)) ∧ (∃ g ∈ G, g (ι i) = ι (z i)) := by
      intro i
      refine ⟨⟨y', hyG, by
        simp [y', swap_apply_of_ne_of_ne (ha_ne i).symm (hb_ne i).symm, hext2_ι]⟩, ?_⟩
      by_cases hiu : i = u
      · subst i
        refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hzG hyG) hzG, ?_⟩
        simp only [Perm.mul_apply, hz_ub, hy_ba]
        have hne3 : ι (z u) ≠ ι u := fun h => hzu_ne (hι_inj h)
        simp [z', φ, swap_apply_of_ne_of_ne (ha_ne u) hab, hext2_ι,
          swap_apply_of_ne_of_ne hne3 (ha_ne _).symm]
      · by_cases hzi : z i = u
        · refine ⟨z' * y' * z', G.mul_mem (G.mul_mem hzG hyG) hzG, ?_⟩
          have hne_iu : ι i ≠ ι u := fun h => hiu (hι_inj h)
          have hzi_a : z' (ι i) = a := by
            simp [z', φ, swap_apply_of_ne_of_ne hne_iu (hb_ne i).symm,
              swap_apply_of_ne_of_ne hne_iu (ha_ne i).symm, hext2_ι, hzi]
          simp only [Perm.mul_apply, hzi_a, hy_ab, hz_bu, hzi]
        · refine ⟨z', hzG, ?_⟩
          have hne_iu : ι i ≠ ι u := fun h => hiu (hι_inj h)
          have hne_zu : ι (z i) ≠ ι u := fun h => hzi (hι_inj h)
          simp [z', φ, swap_apply_of_ne_of_ne hne_iu (hb_ne i).symm,
            swap_apply_of_ne_of_ne hne_iu (ha_ne i).symm, hext2_ι,
            swap_apply_of_ne_of_ne hne_zu (ha_ne _).symm]
    have hlift : ∀ g0 ∈ Subgroup.closure ({y, z} : Set (Perm (Fin d))),
        ∀ i : Fin d, ∃ g ∈ G, g (ι i) = ι (g0 i) := by
      intro g0 hg0
      induction hg0 using Subgroup.closure_induction with
      | mem s hs =>
        intro i; rcases hs with rfl | rfl
        · exact (hstep i).1
        · exact (hstep i).2
      | one => intro i; exact ⟨1, G.one_mem, rfl⟩
      | mul f1 f2 _ _ ih1 ih2 =>
        intro i
        rcases ih2 i with ⟨g2, hg2, h2⟩
        rcases ih1 (f2 i) with ⟨g1, hg1, h1⟩
        exact ⟨g1 * g2, G.mul_mem hg1 hg2, by simp [h2, h1]⟩
      | inv f _ ih =>
        intro i
        rcases ih (f⁻¹ i) with ⟨g, hg, h⟩
        refine ⟨g⁻¹, G.inv_mem hg, ?_⟩
        have h' : g (ι (f⁻¹ i)) = ι i := by simpa using h
        rw [← h', perm_inv_apply]
    have hreach : ∀ v : Fin (d + 2), ∃ g ∈ G, g a = v := by
      intro v
      by_cases hva : v = a
      · subst hva; exact ⟨1, G.one_mem, rfl⟩
      · by_cases hvb : v = b
        · subst hvb; exact ⟨y', hyG, hy_ab⟩
        · obtain ⟨k1, rfl⟩ := Fin.exists_succ_eq.mpr hva
          have hk1_ne0 : k1 ≠ 0 := fun h => hvb (by rw [h]; rfl)
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk1_ne0
          rcases htr_yz u i with ⟨g0, hg0, hgi⟩
          rcases hlift g0 hg0 u with ⟨g, hg, hgg⟩
          refine ⟨g * z' * y', G.mul_mem (G.mul_mem hg hzG) hyG, ?_⟩
          simp only [Perm.mul_apply, hy_ab, hz_bu, hgg, hgi]; rfl
    intro v1 v2
    rcases hreach v1 with ⟨g1, hg1, h1⟩
    rcases hreach v2 with ⟨g2, hg2, h2⟩
    exact ⟨g2 * g1⁻¹, G.mul_mem hg2 (G.inv_mem hg1), by simp [← h1, h2]⟩
  -- 3. Cycle structure of `x' = (ext2 x * swap (ι (y u)) b) * swap (ι (x⁻¹ u)) a`
  let x₁ := ext2 x * swap (ι (y u)) b
  have hnb1 : ¬ (ext2 x).SameCycle (ι (y u)) b := hext2_not_b x (y u)
  have hsc_xinv : x.SameCycle u (x⁻¹ u) := ⟨-1, by simp⟩
  have hx1_sc_xinv : ¬ x₁.SameCycle (ι (x⁻¹ u)) a := by
    have h1 : ¬ (ext2 x).SameCycle (ι (y u)) (ι (x⁻¹ u)) := fun h =>
      hsep (hsc_xinv.trans ((hext2_sc x (y u) (x⁻¹ u)).mp h).symm)
    have h2 : ¬ (ext2 x).SameCycle b (ι (x⁻¹ u)) := fun h => hext2_not_b x (x⁻¹ u) h.symm
    rw [sameCycle_mul_swap_other (ext2 x) h1 h2]
    exact hext2_not_a x (x⁻¹ u)
  have hoL_x1_xinv : oL x₁ (ι (x⁻¹ u)) = oL x u := by
    have h1 : ¬ (ext2 x).SameCycle (ι (y u)) (ι (x⁻¹ u)) := fun h =>
      hsep (hsc_xinv.trans ((hext2_sc x (y u) (x⁻¹ u)).mp h).symm)
    have h2 : ¬ (ext2 x).SameCycle b (ι (x⁻¹ u)) := fun h => hext2_not_b x (x⁻¹ u) h.symm
    rw [oL_mul_swap_other (ext2 x) h1 h2, hext2_oL_ι, ← oL_of_sameCycle hsc_xinv]
  have hoL_x1_a : oL x₁ a = 1 := by
    have h1 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
    have h2 : ¬ (ext2 x).SameCycle b a := fun h => hext2_not_ab x h.symm
    rw [oL_mul_swap_other (ext2 x) h1 h2, hext2_oL_a]
  have hfx' : fullCycleType x' + {oL x u, oL x (y u)} =
      fullCycleType x + {oL x u + 1, oL x (y u) + 1} := by
    have hm1 := fullCycleType_mul_swap (ext2 x) hnb1
    rw [hext2_fct, hext2_oL_ι, hext2_oL_b] at hm1
    have hm2 := fullCycleType_mul_swap x₁ hx1_sc_xinv
    rw [hoL_x1_xinv, hoL_x1_a] at hm2
    have hsum : fullCycleType x' + {oL x u, oL x (y u)} + ({1} + {1}) =
        (fullCycleType x + {oL x u + 1, oL x (y u) + 1}) + ({1} + {1}) := by
      have hp1 : ({oL x u, 1} : Multiset ℕ) = {oL x u} + {1} := rfl
      have hp2 : ({oL x (y u), 1} : Multiset ℕ) = {oL x (y u)} + {1} := rfl
      have hp3 : ({1, 1} : Multiset ℕ) = {1} + {1} := rfl
      have hp4 : ({oL x u, oL x (y u)} : Multiset ℕ) = {oL x u} + {oL x (y u)} := rfl
      have hp5 : ({oL x u + 1, oL x (y u) + 1} : Multiset ℕ) = {oL x u + 1} + {oL x (y u) + 1} := rfl
      rw [hp1] at hm2; rw [hp2, hp3] at hm1
      calc fullCycleType x' + {oL x u, oL x (y u)} + ({1} + {1})
          = (fullCycleType x' + ({oL x u} + {1})) + {oL x (y u)} + {1} := by rw [hp4]; abel
        _ = (fullCycleType x₁ + {oL x u + 1}) + {oL x (y u)} + {1} := by rw [hm2]
        _ = (fullCycleType x₁ + ({oL x (y u)} + {1})) + {oL x u + 1} := by abel
        _ = (fullCycleType x + ({1} + {1}) + {oL x (y u) + 1}) + {oL x u + 1} := by rw [hm1]
        _ = (fullCycleType x + {oL x u + 1, oL x (y u) + 1}) + ({1} + {1}) := by rw [hp5]; abel
    exact add_right_cancel hsum
  -- 4. Cycle structure of `y' = ext2 y * swap a b`
  have hfy' : fullCycleType y' = fullCycleType y + {2} := by
    have hm := fullCycleType_mul_swap (ext2 y) (hext2_not_ab y)
    rw [hext2_fct, hext2_oL_a, hext2_oL_b] at hm
    have hcancel : fullCycleType y' + {1, 1} = (fullCycleType y + {2}) + {1, 1} := by
      calc fullCycleType y' + {1, 1}
          = fullCycleType y + {1, 1} + {1 + 1} := hm
        _ = (fullCycleType y + {2}) + {1, 1} := by abel
    exact add_right_cancel hcancel
  -- 5. Cycle structure of `z' = (φ * ext2 z * φ) * swap (ι u) b`
  let z₀ := φ * ext2 z * φ
  have hφ_inv : φ⁻¹ = φ := swap_inv _ _
  have hφ_sc : ∀ p q : Fin (d + 2), z₀.SameCycle (φ p) (φ q) ↔ (ext2 z).SameCycle p q := by
    intro p q
    have hpow : ∀ n : ℤ, z₀ ^ n = φ * (ext2 z ^ n) * φ := fun n => by
      have h1 : z₀ = φ * ext2 z * φ⁻¹ := by rw [hφ_inv]
      rw [h1, conj_zpow, hφ_inv]
    constructor
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      have h1 := congrArg φ hn
      rw [hpow n, Perm.mul_apply, Perm.mul_apply, swap_apply_self, swap_apply_self, swap_apply_self] at h1
      exact h1
    · rintro ⟨n, hn⟩; refine ⟨n, ?_⟩
      rw [hpow n, Perm.mul_apply, Perm.mul_apply, swap_apply_self, hn]
  have hφ_oL : ∀ p : Fin (d + 2), oL z₀ (φ p) = oL (ext2 z) p := by
    intro p; simp only [oL]
    refine Finset.card_bij (fun v _ => φ v) ?_ ?_ ?_
    · intro v hv; rw [mem_orbSet] at hv ⊢
      have hv' : z₀.SameCycle (φ p) (φ (φ v)) := by simpa [φ] using hv
      exact (hφ_sc p (φ v)).mp hv'
    · intro v1 _ v2 _ h; exact φ.injective h
    · intro q hq; refine ⟨φ q, ?_, swap_apply_self _ _ q⟩
      rw [mem_orbSet] at hq ⊢; exact (hφ_sc p q).mpr hq
  have hφ_b : φ b = b := swap_apply_of_ne_of_ne (hb_ne u) hab.symm
  have hz0_nb : ¬ z₀.SameCycle (ι u) b := by
    have h1 : ι u = φ a := (swap_apply_right (ι u) a).symm
    rw [h1, ← hφ_b, hφ_sc]; exact hext2_not_ab z
  have hfz' : fullCycleType z' = fullCycleType z + {2} := by
    have hm := fullCycleType_mul_swap z₀ hz0_nb
    have hz0_fct : fullCycleType z₀ = fullCycleType z + {1, 1} := by
      have h1 : z₀ = φ * ext2 z * φ⁻¹ := by rw [hφ_inv]
      rw [h1, fullCycleType_conj, hext2_fct]
    have hoL_z0_u : oL z₀ (ι u) = 1 := by
      rw [show ι u = φ a from (swap_apply_right _ _).symm, hφ_oL, hext2_oL_a]
    have hoL_z0_b : oL z₀ b = 1 := by rw [← hφ_b, hφ_oL, hext2_oL_b]
    rw [hz0_fct, hoL_z0_u, hoL_z0_b] at hm
    have hcancel : fullCycleType z' + {1, 1} = (fullCycleType z + {2}) + {1, 1} := by
      calc fullCycleType z' + {1, 1}
          = fullCycleType z + {1, 1} + {1 + 1} := hm
        _ = (fullCycleType z + {2}) + {1, 1} := by abel
    exact add_right_cancel hcancel
  -- 6. Detailed `SameCycle` and `oL` facts for `x'`, `y'`, `z'`
  have hx1_sc_ι : ∀ v w : Fin d, x₁.SameCycle (ι v) (ι w) ↔ x.SameCycle v w := by
    intro v w
    by_cases hv : x.SameCycle (y u) v
    · have h1 : x₁.SameCycle (ι (y u)) (ι v) :=
        (sameCycle_mul_swap (ext2 x) hnb1 _).mpr (Or.inl ((hext2_sc x _ _).mpr hv))
      constructor
      · intro hsc
        rcases (sameCycle_mul_swap (ext2 x) hnb1 _).mp (h1.trans hsc) with hbl | hbr
        · exact hv.symm.trans ((hext2_sc x _ _).mp hbl)
        · exact absurd hbr.symm (hext2_not_b x w)
      · intro hvw
        exact h1.symm.trans ((sameCycle_mul_swap (ext2 x) hnb1 _).mpr (Or.inl ((hext2_sc x _ _).mpr (hv.trans hvw))))
    · have hna : ¬ (ext2 x).SameCycle (ι (y u)) (ι v) := fun h => hv ((hext2_sc x _ _).mp h)
      have hnb : ¬ (ext2 x).SameCycle b (ι v) := fun h => hext2_not_b x v h.symm
      rw [sameCycle_mul_swap_other (ext2 x) hna hnb, hext2_sc]
  have hx'_sc_ι : ∀ v w : Fin d, x'.SameCycle (ι v) (ι w) ↔ x.SameCycle v w := by
    intro v w
    by_cases hv : x.SameCycle (x⁻¹ u) v
    · have h1 : x'.SameCycle (ι (x⁻¹ u)) (ι v) :=
        (sameCycle_mul_swap x₁ hx1_sc_xinv _).mpr (Or.inl ((hx1_sc_ι _ _).mpr hv))
      constructor
      · intro hsc
        rcases (sameCycle_mul_swap x₁ hx1_sc_xinv _).mp (h1.trans hsc) with hbl | hbr
        · exact hv.symm.trans ((hx1_sc_ι _ _).mp hbl)
        · have hna : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
          have hnb : ¬ (ext2 x).SameCycle b a := fun h => hext2_not_ab x h.symm
          have h2 := (sameCycle_mul_swap_other (ext2 x) hna hnb).mp hbr
          exact absurd h2.symm (hext2_not_a x w)
      · intro hvw
        exact h1.symm.trans ((sameCycle_mul_swap x₁ hx1_sc_xinv _).mpr (Or.inl ((hx1_sc_ι _ _).mpr (hv.trans hvw))))
    · have hna : ¬ x₁.SameCycle (ι (x⁻¹ u)) (ι v) := fun h => hv ((hx1_sc_ι _ _).mp h)
      have hnb : ¬ x₁.SameCycle a (ι v) := fun h => by
        have h1 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
        have h2 : ¬ (ext2 x).SameCycle b a := fun hc => hext2_not_ab x hc.symm
        exact hext2_not_a x v ((sameCycle_mul_swap_other (ext2 x) h1 h2).mp h).symm
      rw [sameCycle_mul_swap_other x₁ hna hnb, hx1_sc_ι]
  have hx'_ua : x'.SameCycle (ι u) a := by
    have h1 : x'.SameCycle (ι (x⁻¹ u)) (ι u) := (hx'_sc_ι _ _).mpr ⟨1, by simp⟩
    have h2 : x'.SameCycle (ι (x⁻¹ u)) a :=
      (sameCycle_mul_swap x₁ hx1_sc_xinv a).mpr (Or.inr (SameCycle.refl _ a))
    exact h1.symm.trans h2
  have hx'_yub : x'.SameCycle (ι (y u)) b := by
    have h1 : x₁.SameCycle (ι (y u)) b :=
      (sameCycle_mul_swap (ext2 x) hnb1 b).mpr (Or.inr (SameCycle.refl _ b))
    have hna : ¬ x₁.SameCycle (ι (x⁻¹ u)) (ι (y u)) := fun h =>
      hsep (hsc_xinv.trans ((hx1_sc_ι _ _).mp h))
    have hnb : ¬ x₁.SameCycle a (ι (y u)) := fun h => by
      have h2 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
      have h3 : ¬ (ext2 x).SameCycle b a := fun hc => hext2_not_ab x hc.symm
      exact hext2_not_a x (y u) ((sameCycle_mul_swap_other (ext2 x) h2 h3).mp h).symm
    exact (sameCycle_mul_swap_other x₁ hna hnb).mpr h1
  have hx'_not_ab : ¬ x'.SameCycle a b := fun h =>
    hsep ((hx'_sc_ι u (y u)).mp ((hx'_ua.trans h).trans hx'_yub.symm))
  refine ⟨hmul', htr', hfx', hfy', hfz', hx'_ua, hx'_yub, hx'_not_ab, ?_, ?_, ?_, hx'_sc_ι,
    ?_, ?_, by simp [y', hext2_b], by simp [y', hext2_a],
    fun v => by simp [y', swap_apply_of_ne_of_ne (ha_ne v).symm (hb_ne v).symm, hext2_ι],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hsc : x'.SameCycle (ι (x⁻¹ u)) (ι v) :=
      (hx'_sc_ι _ _).mpr (hsc_xinv.symm.trans hv)
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left x₁ hx1_sc_xinv, hoL_x1_xinv, hoL_x1_a,
      oL_of_sameCycle hv]
  · intro v hv
    have hna : ¬ x₁.SameCycle (ι (x⁻¹ u)) (ι v) := fun h =>
      hsep (hsc_xinv.trans (((hx1_sc_ι _ _).mp h).trans hv.symm))
    have hnb : ¬ x₁.SameCycle a (ι v) := fun h => by
      have h1 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
      have h2 : ¬ (ext2 x).SameCycle b a := fun hc => hext2_not_ab x hc.symm
      exact hext2_not_a x v ((sameCycle_mul_swap_other (ext2 x) h1 h2).mp h).symm
    rw [oL_mul_swap_other x₁ hna hnb]
    have hsc1 : x₁.SameCycle (ι (y u)) (ι v) := (hx1_sc_ι _ _).mpr hv
    rw [← oL_of_sameCycle hsc1, oL_mul_swap_left (ext2 x) hnb1, hext2_oL_ι, hext2_oL_b,
      oL_of_sameCycle hv]
  · intro v hnu hnyu
    have hna : ¬ x₁.SameCycle (ι (x⁻¹ u)) (ι v) := fun h =>
      hnu (hsc_xinv.trans ((hx1_sc_ι _ _).mp h))
    have hnb : ¬ x₁.SameCycle a (ι v) := fun h => by
      have h1 : ¬ (ext2 x).SameCycle (ι (y u)) a := hext2_not_a x (y u)
      have h2 : ¬ (ext2 x).SameCycle b a := fun hc => hext2_not_ab x hc.symm
      exact hext2_not_a x v ((sameCycle_mul_swap_other (ext2 x) h1 h2).mp h).symm
    have hna2 : ¬ (ext2 x).SameCycle (ι (y u)) (ι v) := fun h => hnyu ((hext2_sc x _ _).mp h)
    have hnb2 : ¬ (ext2 x).SameCycle b (ι v) := fun h => hext2_not_b x v h.symm
    rw [oL_mul_swap_other x₁ hna hnb, oL_mul_swap_other (ext2 x) hna2 hnb2, hext2_oL_ι]
  · rw [oL_mul_swap_left (ext2 y) (hext2_not_ab y), hext2_oL_a, hext2_oL_b]
  · exact (sameCycle_mul_swap (ext2 y) (hext2_not_ab y) b).mpr (Or.inr (SameCycle.refl _ b))
  · intro v
    have hna : ¬ (ext2 y).SameCycle a (ι v) := fun h => hext2_not_a y v h.symm
    have hnb : ¬ (ext2 y).SameCycle b (ι v) := fun h => hext2_not_b y v h.symm
    refine ⟨by rw [oL_mul_swap_other (ext2 y) hna hnb, hext2_oL_ι], fun hsc => ?_⟩
    rcases (sameCycle_mul_swap (ext2 y) (hext2_not_ab y) (ι v)).mp hsc with h1 | h2
    · exact hna h1
    · exact hnb h2
  · intro v w
    have hna : ¬ (ext2 y).SameCycle a (ι v) := fun h => hext2_not_a y v h.symm
    have hnb : ¬ (ext2 y).SameCycle b (ι v) := fun h => hext2_not_b y v h.symm
    rw [sameCycle_mul_swap_other (ext2 y) hna hnb, hext2_sc]
  · have hsc : z'.SameCycle (ι u) b :=
      (sameCycle_mul_swap z₀ hz0_nb b).mpr (Or.inr (SameCycle.refl _ b))
    rw [← oL_of_sameCycle hsc, oL_mul_swap_left z₀ hz0_nb,
      show ι u = φ a from (swap_apply_right _ _).symm, ← hφ_b, hφ_oL, hφ_oL, hext2_oL_a, hext2_oL_b]
  · exact ((sameCycle_mul_swap z₀ hz0_nb b).mpr (Or.inr (SameCycle.refl _ b))).symm
  · intro v
    have hna : ¬ z₀.SameCycle (ι u) (φ (ι v)) := by
      rw [show ι u = φ a from (swap_apply_right _ _).symm, hφ_sc]
      exact fun h => hext2_not_a z v h.symm
    have hnb : ¬ z₀.SameCycle b (φ (ι v)) := by
      rw [← hφ_b, hφ_sc]; exact fun h => hext2_not_b z v h.symm
    refine ⟨by rw [oL_mul_swap_other z₀ hna hnb, hφ_oL, hext2_oL_ι], fun hsc => ?_⟩
    have hsc' : z'.SameCycle (ι u) (φ (ι v)) :=
      ((sameCycle_mul_swap z₀ hz0_nb b).mpr (Or.inr (SameCycle.refl _ b))).trans hsc
    rcases (sameCycle_mul_swap z₀ hz0_nb (φ (ι v))).mp hsc' with h1 | h2
    · exact hna h1
    · exact hnb h2
  · intro v w
    have hna : ¬ z₀.SameCycle (ι u) (φ (ι v)) := by
      rw [show ι u = φ a from (swap_apply_right _ _).symm, hφ_sc]
      exact fun h => hext2_not_a z v h.symm
    have hnb : ¬ z₀.SameCycle b (φ (ι v)) := by
      rw [← hφ_b, hφ_sc]; exact fun h => hext2_not_b z v h.symm
    rw [sameCycle_mul_swap_other z₀ hna hnb, hφ_sc, hext2_sc]

private def HasSubState (r p d nb nc : ℕ) (F : Fin r → ℕ) (bw : Fin nb → ℕ) (bc : Fin nc → ℕ)
    (wTouch : Fin nb → Fin r → Prop) (cTouch : Fin nc → Fin r → Prop)
    (adj : Fin nb → Fin nc → Prop)
    (fa fb : Fin p → Fin r) (ew : Fin p → Fin nb) (ec : Fin p → Fin nc) : Prop :=
  ∃ (x y z : Perm (Fin d)) (G : Fin r → Fin d) (W : Fin nb → Fin d) (C : Fin nc → Fin d)
    (E : Fin p → Fin d),
    x * y * z = 1 ∧ Transitive x y z ∧
    fullCycleType x = (List.ofFn F : Multiset ℕ) ∧
    (∀ t, oL x (G t) = F t) ∧ (∀ t₁ t₂, t₁ ≠ t₂ → ¬ x.SameCycle (G t₁) (G t₂)) ∧
    (∀ i, oL y (W i) = bw i) ∧ (∀ i₁ i₂, i₁ ≠ i₂ → ¬ y.SameCycle (W i₁) (W i₂)) ∧
    (∀ j, oL z (C j) = bc j) ∧ (∀ j₁ j₂, j₁ ≠ j₂ → ¬ z.SameCycle (C j₁) (C j₂)) ∧
    fullCycleType y = (List.ofFn bw : Multiset ℕ) ∧
    fullCycleType z = (List.ofFn bc : Multiset ℕ) ∧
    (∀ i t, wTouch i t → ∃ e : Fin d, y.SameCycle (W i) e ∧ x.SameCycle (G t) (y e)) ∧
    (∀ j t, cTouch j t → ∃ e : Fin d, z.SameCycle (C j) e ∧ x.SameCycle (G t) (y e)) ∧
    (∀ i j, adj i j → ∃ e : Fin d, y.SameCycle (W i) e ∧ z.SameCycle (C j) e) ∧
    (∀ k₁ k₂, k₁ ≠ k₂ → E k₁ ≠ E k₂) ∧
    (∀ k, fa k ≠ fb k ∧ x.SameCycle (G (fa k)) (E k) ∧ x.SameCycle (G (fb k)) (y (E k)) ∧
      y.SameCycle (W (ew k)) (E k) ∧ z.SameCycle (C (ec k)) (E k))

private lemma subState_to_facesState {r p d nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop}
    {fa fb : Fin p → Fin r} {ew : Fin p → Fin nb} {ec : Fin p → Fin nc}
    (h : HasSubState r p d nb nc F bw bc wTouch cTouch adj fa fb ew ec) :
    HasFacesState r d 0 nb nc F bw bc wTouch cTouch adj 0 0 := by
  rcases h with ⟨x, y, z, G, W, C, _, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz,
    hwt, hct, hadj, _, _⟩
  exact ⟨x, y, z, G, W, C, hxyz, htr, by simpa using hfx, hG, hGd, hW, hWd, hC, hCd,
    by simpa using hfy, by simpa using hfz, hwt, hct, hadj⟩

private lemma subState_step {r p d nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop}
    {fa fb : Fin p → Fin r} {ew : Fin p → Fin nb} {ec : Fin p → Fin nc}
    (h : HasSubState r p d nb nc F bw bc wTouch cTouch adj fa fb ew ec)
    (k₀ : Fin p) :
    HasSubState r p (d + 2) (nb + 1) (nc + 1)
      (Function.update (Function.update F (fa k₀) (F (fa k₀) + 1)) (fb k₀) (F (fb k₀) + 1))
      (Fin.snoc bw 2) (Fin.snoc bc 2)
      (Fin.snoc wTouch (fun t => t = fa k₀ ∨ t = fb k₀))
      (Fin.snoc cTouch (fun t => t = fa k₀ ∨ t = fb k₀))
      (fun i j =>
        i.lastCases
          (j.lastCases True (fun j0 => j0 = ec k₀))
          (fun i0 => j.lastCases (i0 = ew k₀)
            (fun j0 => adj i0 j0 ∧ ¬ (i0 = ew k₀ ∧ j0 = ec k₀))))
      fa fb
      (Function.update (fun k => Fin.castSucc (ew k)) k₀ (Fin.last nb))
      (fun k => Fin.castSucc (ec k)) := by
  rcases h with ⟨x, y, z, G, W, C, E, hxyz, htr, hfx, hG, hGd, hW, hWd, hC, hCd, hfy, hfz,
    hwt, hct, hadj, hE_inj, hE_prop⟩
  rcases hE_prop k₀ with ⟨hfab0, hGfa0, hGfb0, hW0, hC0⟩
  have hsep : ¬ x.SameCycle (E k₀) (y (E k₀)) := fun hc =>
    hGd (fa k₀) (fb k₀) hfab0 ((hGfa0.trans hc).trans hGfb0.symm)
  rcases subdivide_edge_perm hxyz htr (E k₀) hsep with
    ⟨hxyz', htr', hfx', hfy', hfz', hx'_ua, hx'_yub, hx'_nab,
      hx'_oL1, hx'_oL2, hx'_oL0, hx'_sc,
      hy'_oLa, hy'_ab, hy'_a, hy'_b, hy'_ι, hy'_oLι, hy'_sc,
      hz'_oLb, hz'_bu, hz'_oLφ, hz'_sc⟩
  let a : Fin (d + 2) := 0
  let b : Fin (d + 2) := 1
  let ι : Fin d → Fin (d + 2) := fun i => i.succ.succ
  let φ : Perm (Fin (d + 2)) := swap (ι (E k₀)) a
  let x' : Perm (Fin (d + 2)) := ext0 (ext0 x) * swap (ι (y (E k₀))) b * swap (ι (x⁻¹ (E k₀))) a
  let y' : Perm (Fin (d + 2)) := ext0 (ext0 y) * swap a b
  let z' : Perm (Fin (d + 2)) := φ * ext0 (ext0 z) * φ * swap (ι (E k₀)) b
  let G' : Fin r → Fin (d + 2) := fun t => ι (G t)
  let W' : Fin (nb + 1) → Fin (d + 2) := Fin.snoc (fun i => ι (W i)) a
  let C' : Fin (nc + 1) → Fin (d + 2) := Fin.snoc (fun j => φ (ι (C j))) b
  let E' : Fin p → Fin (d + 2) := Function.update (fun k => ι (E k)) k₀ a
  have hfx_new : fullCycleType x' =
      (List.ofFn (Function.update (Function.update F (fa k₀) (F (fa k₀) + 1))
        (fb k₀) (F (fb k₀) + 1)) : Multiset ℕ) := by
    have hoL1 : oL x (E k₀) = F (fa k₀) := by rw [← oL_of_sameCycle hGfa0, hG]
    have hoL2 : oL x (y (E k₀)) = F (fb k₀) := by rw [← oL_of_sameCycle hGfb0, hG]
    rw [hoL1, hoL2, hfx] at hfx'
    have hupd1 := ofFn_update_add_one F (fa k₀)
    have hupd2 := ofFn_update_add_one (Function.update F (fa k₀) (F (fa k₀) + 1)) (fb k₀)
    rw [Function.update_of_ne hfab0.symm] at hupd2
    have h1 : fullCycleType x' + ({F (fa k₀)} + {F (fb k₀)}) =
        (List.ofFn (Function.update (Function.update F (fa k₀) (F (fa k₀) + 1))
          (fb k₀) (F (fb k₀) + 1)) : Multiset ℕ) + ({F (fa k₀)} + {F (fb k₀)}) := by
      have hp1 : ({F (fa k₀), F (fb k₀)} : Multiset ℕ) = {F (fa k₀)} + {F (fb k₀)} := rfl
      have hp2 : ({F (fa k₀) + 1, F (fb k₀) + 1} : Multiset ℕ) = {F (fa k₀) + 1} + {F (fb k₀) + 1} := rfl
      rw [hp1, hp2] at hfx'
      calc fullCycleType x' + ({F (fa k₀)} + {F (fb k₀)})
          = (List.ofFn F : Multiset ℕ) + ({F (fa k₀) + 1} + {F (fb k₀) + 1}) := hfx'
        _ = ((List.ofFn F : Multiset ℕ) + {F (fa k₀) + 1}) + {F (fb k₀) + 1} := by abel
        _ = ((List.ofFn (Function.update F (fa k₀) (F (fa k₀) + 1)) : Multiset ℕ) + {F (fa k₀)}) +
            {F (fb k₀) + 1} := by rw [← hupd1]
        _ = ((List.ofFn (Function.update F (fa k₀) (F (fa k₀) + 1)) : Multiset ℕ) +
            {F (fb k₀) + 1}) + {F (fa k₀)} := by abel
        _ = ((List.ofFn (Function.update (Function.update F (fa k₀) (F (fa k₀) + 1))
            (fb k₀) (F (fb k₀) + 1)) : Multiset ℕ) + {F (fb k₀)}) + {F (fa k₀)} := by rw [← hupd2]
        _ = _ := by abel
    exact add_right_cancel h1
  have hfy_new : fullCycleType y' = (List.ofFn (Fin.snoc bw 2) : Multiset ℕ) := by
    rw [hfy', hfy, ofFn_snoc_multiset]
  have hfz_new : fullCycleType z' = (List.ofFn (Fin.snoc bc 2) : Multiset ℕ) := by
    rw [hfz', hfz, ofFn_snoc_multiset]
  refine ⟨x', y', z', G', W', C', E', hxyz', htr', hfx_new, ?_, ?_, ?_, ?_, ?_, ?_,
    hfy_new, hfz_new, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    by_cases htb : t = fb k₀
    · subst htb; simp only [Function.update_self]
      rw [hx'_oL2 (G (fb k₀)) hGfb0.symm, hG (fb k₀)]
    · rw [Function.update_of_ne htb]
      by_cases hta : t = fa k₀
      · subst hta; simp only [Function.update_self]
        rw [hx'_oL1 (G (fa k₀)) hGfa0.symm, hG (fa k₀)]
      · rw [Function.update_of_ne hta]
        rw [hx'_oL0 (G t) (fun hc => hGd (fa k₀) t (Ne.symm hta) (hGfa0.trans hc))
          (fun hc => hGd (fb k₀) t (Ne.symm htb) (hGfb0.trans hc)), hG t]
  · intro t₁ t₂ hne hsc; exact hGd t₁ t₂ hne ((hx'_sc _ _).mp hsc)
  · intro i
    induction i using Fin.lastCases with
    | last => simp only [W', Fin.snoc_last]; exact hy'_oLa
    | cast i0 => simp only [W', Fin.snoc_castSucc]; rw [(hy'_oLι (W i0)).1, hW i0]
  · intro i₁ i₂
    induction i₁ using Fin.lastCases with
    | last =>
      induction i₂ using Fin.lastCases with
      | last => intro hne; exact absurd rfl hne
      | cast j0 => intro _ hsc; simp only [W', Fin.snoc_last, Fin.snoc_castSucc] at hsc; exact (hy'_oLι (W j0)).2 hsc
    | cast i0 =>
      induction i₂ using Fin.lastCases with
      | last => intro _ hsc; simp only [W', Fin.snoc_last, Fin.snoc_castSucc] at hsc; exact (hy'_oLι (W i0)).2 hsc.symm
      | cast j0 =>
        intro hne hsc; simp only [W', Fin.snoc_castSucc] at hsc
        exact hWd i0 j0 (fun hc => hne (by rw [hc])) ((hy'_sc _ _).mp hsc)
  · intro j
    induction j using Fin.lastCases with
    | last => simp only [C', Fin.snoc_last]; exact hz'_oLb
    | cast j0 => simp only [C', Fin.snoc_castSucc]; rw [(hz'_oLφ (C j0)).1, hC j0]
  · intro j₁ j₂
    induction j₁ using Fin.lastCases with
    | last =>
      induction j₂ using Fin.lastCases with
      | last => intro hne; exact absurd rfl hne
      | cast j0 => intro _ hsc; simp only [C', Fin.snoc_last, Fin.snoc_castSucc] at hsc; exact (hz'_oLφ (C j0)).2 hsc
    | cast i0 =>
      induction j₂ using Fin.lastCases with
      | last => intro _ hsc; simp only [C', Fin.snoc_last, Fin.snoc_castSucc] at hsc; exact (hz'_oLφ (C i0)).2 hsc.symm
      | cast j0 =>
        intro hne hsc; simp only [C', Fin.snoc_castSucc] at hsc
        exact hCd i0 j0 (fun hc => hne (by rw [hc])) ((hz'_sc _ _).mp hsc)
  · -- `wTouch'`
    intro i t
    induction i using Fin.lastCases with
    | last =>
      simp only [W', Fin.snoc_last]
      rintro (rfl | rfl)
      · exact ⟨b, hy'_ab, by rw [hy'_b]; exact ((hx'_sc _ _).mpr hGfa0).trans hx'_ua⟩
      · exact ⟨a, SameCycle.refl _ _, by rw [hy'_a]; exact ((hx'_sc _ _).mpr hGfb0).trans hx'_yub⟩
    | cast i0 =>
      simp only [W', Fin.snoc_castSucc]
      intro hit
      rcases hwt i0 t hit with ⟨e, hWe, hge⟩
      exact ⟨ι e, (hy'_sc _ _).mpr hWe, by rw [hy'_ι]; exact (hx'_sc _ _).mpr hge⟩
  · -- `cTouch'`
    intro j t
    induction j using Fin.lastCases with
    | last =>
      simp only [C', Fin.snoc_last]
      rintro (rfl | rfl)
      · exact ⟨b, SameCycle.refl _ _, by rw [hy'_b]; exact ((hx'_sc _ _).mpr hGfa0).trans hx'_ua⟩
      · exact ⟨ι (E k₀), hz'_bu, by rw [hy'_ι]; exact (hx'_sc _ _).mpr hGfb0⟩
    | cast j0 =>
      simp only [C', Fin.snoc_castSucc]
      intro hjt
      rcases hct j0 t hjt with ⟨e, hCe, hge⟩
      by_cases he0 : e = E k₀
      · subst he0
        have ht_eq : t = fb k₀ := by
          by_contra hne; exact hGd (fb k₀) t (Ne.symm hne) (hGfb0.trans hge.symm)
        subst ht_eq
        refine ⟨a, ?_, by rw [hy'_a]; exact ((hx'_sc _ _).mpr hGfb0).trans hx'_yub⟩
        have h1 : a = φ (ι (E k₀)) := (swap_apply_left _ _).symm
        rw [h1]; exact (hz'_sc _ _).mpr hCe
      · have hφe : φ (ι e) = ι e :=
          swap_apply_of_ne_of_ne (fun hc => he0 (Fin.succ_injective _ (Fin.succ_injective _ hc)))
            (Fin.succ_ne_zero _)
        refine ⟨ι e, ?_, by rw [hy'_ι]; exact (hx'_sc _ _).mpr hge⟩
        rw [← hφe]; exact (hz'_sc _ _).mpr hCe
  · -- `adj'`
    intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => intro _; simp only [W', C', Fin.snoc_last]; exact ⟨b, hy'_ab, SameCycle.refl _ _⟩
      | cast j0 =>
        simp only [W', C', Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]
        rintro rfl
        refine ⟨a, SameCycle.refl _ _, ?_⟩
        rw [show a = φ (ι (E k₀)) from (swap_apply_left _ _).symm]
        exact (hz'_sc _ _).mpr hC0
    | cast i0 =>
      induction j using Fin.lastCases with
      | last =>
        simp only [W', C', Fin.snoc_last, Fin.snoc_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc]
        rintro rfl
        exact ⟨ι (E k₀), (hy'_sc _ _).mpr hW0, hz'_bu⟩
      | cast j0 =>
        simp only [W', C', Fin.snoc_castSucc, Fin.lastCases_castSucc]
        rintro ⟨hij, hnot⟩
        rcases hadj i0 j0 hij with ⟨e, hWe, hCe⟩
        have he0 : e ≠ E k₀ := by
          rintro rfl
          apply hnot
          refine ⟨?_, ?_⟩
          · by_contra hne; exact hWd i0 (ew k₀) hne (hWe.trans hW0.symm)
          · by_contra hne; exact hCd j0 (ec k₀) hne (hCe.trans hC0.symm)
        have hφe : φ (ι e) = ι e :=
          swap_apply_of_ne_of_ne (fun hc => he0 (Fin.succ_injective _ (Fin.succ_injective _ hc)))
            (Fin.succ_ne_zero _)
        exact ⟨ι e, (hy'_sc _ _).mpr hWe, by rw [← hφe]; exact (hz'_sc _ _).mpr hCe⟩
  · -- `E'` injective
    intro k₁ k₂ hne
    by_cases h1 : k₁ = k₀
    · subst h1; simp only [E', Function.update_self, Function.update_of_ne hne.symm]
      exact (Fin.succ_ne_zero _).symm
    · by_cases h2 : k₂ = k₀
      · subst h2; simp only [E', Function.update_self, Function.update_of_ne h1]
        exact Fin.succ_ne_zero _
      · simp only [E', Function.update_of_ne h1, Function.update_of_ne h2]
        intro hc; exact hE_inj k₁ k₂ hne (Fin.succ_injective _ (Fin.succ_injective _ hc))
  · -- `E'` properties
    intro k
    by_cases hk : k = k₀
    · subst hk
      simp only [E', W', C', Function.update_self, Fin.snoc_last, Fin.snoc_castSucc]
      refine ⟨hfab0, ((hx'_sc _ _).mpr hGfa0).trans hx'_ua,
        by rw [hy'_a]; exact ((hx'_sc _ _).mpr hGfb0).trans hx'_yub,
        SameCycle.refl _ _, ?_⟩
      rw [show a = φ (ι (E k)) from (swap_apply_left _ _).symm]
      exact (hz'_sc _ _).mpr hC0
    · simp only [E', W', C', Function.update_of_ne hk, Fin.snoc_castSucc]
      rcases hE_prop k with ⟨hfabk, hGfak, hGfbk, hWk, hCk⟩
      have he_ne : E k ≠ E k₀ := hE_inj k k₀ hk
      have hφk : φ (ι (E k)) = ι (E k) :=
        swap_apply_of_ne_of_ne (fun hc => he_ne (Fin.succ_injective _ (Fin.succ_injective _ hc)))
          (Fin.succ_ne_zero _)
      refine ⟨hfabk, (hx'_sc _ _).mpr hGfak,
        by rw [hy'_ι]; exact (hx'_sc _ _).mpr hGfbk,
        (hy'_sc _ _).mpr hWk, by rw [← hφk]; exact (hz'_sc _ _).mpr hCk⟩

private lemma subState_D1 :
    HasSubState 2 1 2 1 1 ![1, 1] ![2] ![2]
      (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
      ![0] ![1] ![0] ![0] := by
  let x : Perm (Fin 2) := 1
  let y : Perm (Fin 2) := swap 0 1
  let z : Perm (Fin 2) := swap 0 1
  refine ⟨x, y, z, ![0, 1], ![0], ![0], ![0], by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, fun k₁ k₂ h => absurd (Subsingleton.elim k₁ k₂) h, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · exact ⟨y, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨y, Subgroup.subset_closure (by simp), by decide⟩
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
  · decide
  · intro t; fin_cases t <;> decide
  · intro t₁ t₂ hne; fin_cases t₁ <;> fin_cases t₂ <;> first | exact absurd rfl hne | decide
  · intro i; fin_cases i; decide
  · intro i₁ i₂ hne; exact absurd (Subsingleton.elim i₁ i₂) hne
  · intro j; fin_cases j; decide
  · intro j₁ j₂ hne; exact absurd (Subsingleton.elim j₁ j₂) hne
  · decide
  · decide
  · intro i t _; fin_cases i; fin_cases t
    · exact ⟨1, ⟨1, by decide⟩, ⟨0, rfl⟩⟩
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · intro j t _; fin_cases j; fin_cases t
    · exact ⟨1, ⟨1, by decide⟩, ⟨0, rfl⟩⟩
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · intro i j _; fin_cases i; fin_cases j; exact ⟨0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · intro k; fin_cases k
    exact ⟨by decide, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩

private lemma subState_F11 :
    HasSubState 3 2 4 1 2 ![1, 1, 2] ![4] ![2, 2]
      (fun _ _ => True)
      (fun j t => j.val = 0 ∧ (t.val = 0 ∨ t.val = 2) ∨ j.val = 1 ∧ (t.val = 1 ∨ t.val = 2))
      (fun _ _ => True)
      ![2, 2] ![0, 1] ![0, 0] ![0, 1] := by
  let y : Perm (Fin 4) := swap 0 1 * swap 1 2 * swap 2 3
  let z : Perm (Fin 4) := swap 0 1 * swap 2 3
  let x : Perm (Fin 4) := swap 0 2
  have hxyz : x * y * z = 1 := by decide
  refine ⟨x, y, z, ![1, 3, 0], ![0], ![0, 2], ![0, 2], hxyz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hy : y ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 4))) :=
      Subgroup.subset_closure (by simp)
    have h0 : ∀ v : Fin 4, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 4))), g 0 = v := by
      intro v; fin_cases v
      · exact ⟨1, Subgroup.one_mem _, rfl⟩
      · exact ⟨y, hy, by decide⟩
      · exact ⟨y ^ 2, Subgroup.pow_mem _ hy 2, by decide⟩
      · exact ⟨y ^ 3, Subgroup.pow_mem _ hy 3, by decide⟩
    rcases h0 i with ⟨g1, hg1, h1⟩
    rcases h0 j with ⟨g2, hg2, h2⟩
    exact ⟨g2 * g1⁻¹, Subgroup.mul_mem _ hg2 (Subgroup.inv_mem _ hg1), by simp [← h1, h2]⟩
  · decide
  · intro t; fin_cases t <;> decide
  · intro t₁ t₂ hne; fin_cases t₁ <;> fin_cases t₂ <;> first | exact absurd rfl hne | decide
  · intro i; fin_cases i; decide
  · intro i₁ i₂ hne; exact absurd (Subsingleton.elim i₁ i₂) hne
  · intro j; fin_cases j <;> decide
  · intro j₁ j₂ hne; fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide
  · decide
  · decide
  · intro i t _; fin_cases i; fin_cases t
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨2, ⟨2, by decide⟩, ⟨0, by decide⟩⟩
    · exact ⟨1, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
  · intro j t hj; fin_cases j <;> fin_cases t <;> simp at hj
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨1, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
    · exact ⟨2, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨3, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
  · intro i j _; fin_cases i; fin_cases j
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨2, ⟨2, by decide⟩, ⟨0, rfl⟩⟩
  · intro k₁ k₂ hne; fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne | decide
  · intro k; fin_cases k
    · exact ⟨by decide, ⟨0, rfl⟩, ⟨0, by decide⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨by decide, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, rfl⟩⟩

private lemma subState_ThetaWW111 :
    HasSubState 3 3 6 2 3 ![2, 2, 2] ![3, 3] ![2, 2, 2]
      (fun _ _ => True)
      (fun j t =>
        (j.val = 0 ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (j.val = 1 ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (j.val = 2 ∧ (t.val = 2 ∨ t.val = 0)))
      (fun _ _ => True)
      ![0, 1, 2] ![1, 2, 0] ![0, 0, 0] ![0, 1, 2] := by
  let x : Perm (Fin 6) := swap 0 4 * swap 1 3 * swap 2 5
  let y : Perm (Fin 6) := swap 0 1 * swap 1 2 * swap 3 4 * swap 4 5
  let z : Perm (Fin 6) := swap 0 3 * swap 1 5 * swap 2 4
  have hxyz : x * y * z = 1 := by decide
  refine ⟨x, y, z, ![0, 1, 2], ![0, 3], ![0, 1, 2], ![0, 1, 2], hxyz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hy : y ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 6))) :=
      Subgroup.subset_closure (by simp)
    have hz : z ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 6))) :=
      Subgroup.subset_closure (by simp)
    have h0 : ∀ v : Fin 6, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 6))), g 0 = v := by
      intro v; fin_cases v
      · exact ⟨1, Subgroup.one_mem _, rfl⟩
      · exact ⟨y, hy, by decide⟩
      · exact ⟨y ^ 2, Subgroup.pow_mem _ hy 2, by decide⟩
      · exact ⟨z, hz, by decide⟩
      · exact ⟨y * z, Subgroup.mul_mem _ hy hz, by decide⟩
      · exact ⟨y ^ 2 * z, Subgroup.mul_mem _ (Subgroup.pow_mem _ hy 2) hz, by decide⟩
    rcases h0 i with ⟨g1, hg1, h1⟩
    rcases h0 j with ⟨g2, hg2, h2⟩
    exact ⟨g2 * g1⁻¹, Subgroup.mul_mem _ hg2 (Subgroup.inv_mem _ hg1), by simp [← h1, h2]⟩
  · decide
  · intro t; fin_cases t <;> decide
  · intro t₁ t₂ hne; fin_cases t₁ <;> fin_cases t₂ <;> first | exact absurd rfl hne | decide
  · intro i; fin_cases i <;> decide
  · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hne | decide
  · intro j; fin_cases j <;> decide
  · intro j₁ j₂ hne; fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide
  · decide
  · decide
  · intro i t _; fin_cases i <;> fin_cases t
    · exact ⟨2, ⟨2, by decide⟩, ⟨0, by decide⟩⟩
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨1, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
    · exact ⟨3, ⟨0, rfl⟩, ⟨1, by decide⟩⟩
    · exact ⟨5, ⟨2, by decide⟩, ⟨1, by decide⟩⟩
    · exact ⟨4, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
  · intro j t hj; fin_cases j <;> fin_cases t <;> simp at hj
    · exact ⟨3, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨5, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
    · exact ⟨1, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨2, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨4, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
  · intro i j _; fin_cases i <;> fin_cases j
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨1, ⟨1, by decide⟩, ⟨0, rfl⟩⟩
    · exact ⟨2, ⟨2, by decide⟩, ⟨0, rfl⟩⟩
    · exact ⟨3, ⟨0, rfl⟩, ⟨1, by decide⟩⟩
    · exact ⟨5, ⟨2, by decide⟩, ⟨1, by decide⟩⟩
    · exact ⟨4, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
  · intro k₁ k₂ hne; fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne | decide
  · intro k; fin_cases k
    · exact ⟨by decide, ⟨0, rfl⟩, ⟨0, by decide⟩, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨by decide, ⟨0, rfl⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, rfl⟩⟩
    · exact ⟨by decide, ⟨0, rfl⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, rfl⟩⟩

private lemma subState_iter (n : ℕ) :
    ∀ {r p d nb nc : ℕ} {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
      {adj : Fin nb → Fin nc → Prop}
      {fa fb : Fin p → Fin r} {ew : Fin p → Fin nb} {ec : Fin p → Fin nc},
      HasSubState r p d nb nc F bw bc wTouch cTouch adj fa fb ew ec →
      ∀ (k₀ : Fin p),
      ∃ (adj' : Fin (nb + n) → Fin (nc + n) → Prop) (ew' : Fin p → Fin (nb + n)),
        (∀ i : Fin nb, ∀ j : Fin nc, adj i j → ¬ (i = ew k₀ ∧ j = ec k₀) →
          adj' (Fin.castLE (Nat.le_add_right nb n) i) (Fin.castLE (Nat.le_add_right nc n) j)) ∧
        (n = 0 → adj (ew k₀) (ec k₀) →
          adj' (Fin.castLE (Nat.le_add_right nb n) (ew k₀))
               (Fin.castLE (Nat.le_add_right nc n) (ec k₀))) ∧
        (∀ m (hm : m < n), adj' ⟨nb + m, by omega⟩ ⟨nc + m, by omega⟩) ∧
        (∀ m (hm : m + 1 < n), adj' ⟨nb + m, by omega⟩ ⟨nc + m + 1, by omega⟩) ∧
        (∀ hn : 0 < n,
          adj' (Fin.castLE (Nat.le_add_right nb n) (ew k₀)) ⟨nc, by omega⟩ ∧
          adj' ⟨nb + n - 1, by omega⟩ (Fin.castLE (Nat.le_add_right nc n) (ec k₀))) ∧
        (n = 0 → ew' k₀ = Fin.castLE (Nat.le_add_right nb n) (ew k₀)) ∧
        (∀ hn : 0 < n, ew' k₀ = ⟨nb + n - 1, by omega⟩) ∧
        (∀ k, k ≠ k₀ → ew' k = Fin.castLE (Nat.le_add_right nb n) (ew k)) ∧
        HasSubState r p (d + 2 * n) (nb + n) (nc + n)
          (Function.update (Function.update F (fa k₀) (F (fa k₀) + n)) (fb k₀) (F (fb k₀) + n))
          (fun i => if h : i.val < nb then bw ⟨i.val, h⟩ else 2)
          (fun j => if h : j.val < nc then bc ⟨j.val, h⟩ else 2)
          (fun i t => if h : i.val < nb then wTouch ⟨i.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀))
          (fun j t => if h : j.val < nc then cTouch ⟨j.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀))
          adj' fa fb ew' (fun k => Fin.castLE (Nat.le_add_right nc n) (ec k)) := by
  induction n with
  | zero =>
    intro r p d nb nc F bw bc wTouch cTouch adj fa fb ew ec h k₀
    refine ⟨adj, ew, fun i j hij _ => hij, fun _ h0 => h0,
      fun _ hm => absurd hm (Nat.not_lt_zero _),
      fun _ hm => absurd hm (Nat.not_lt_zero _),
      fun h0 => absurd h0 (Nat.lt_irrefl 0),
      fun _ => rfl, fun h0 => absurd h0 (Nat.lt_irrefl 0), fun _ _ => rfl, ?_⟩
    have hbw : (fun i : Fin nb => if h : i.val < nb then bw ⟨i.val, h⟩ else 2) = bw := by
      funext i; simp [i.isLt]
    have hbc : (fun j : Fin nc => if h : j.val < nc then bc ⟨j.val, h⟩ else 2) = bc := by
      funext j; simp [j.isLt]
    have hwt : (fun (i : Fin nb) t => if h : i.val < nb then wTouch ⟨i.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀)) = wTouch := by
      funext i t; simp [i.isLt]
    have hct : (fun (j : Fin nc) t => if h : j.val < nc then cTouch ⟨j.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀)) = cTouch := by
      funext j t; simp [j.isLt]
    simpa [Function.update_eq_self, hbw, hbc, hwt, hct] using h
  | succ n ih =>
    intro r p d nb nc F bw bc wTouch cTouch adj fa fb ew ec h k₀
    rcases ih h k₀ with ⟨adj₁, ew₁, hadj_old, hadj_0, hadj_diag, hadj_next, hadj_ends,
      hew1_0, hew1_pos, hew_ne, hst₁⟩
    have hstep := subState_step hst₁ k₀
    rcases hst₁ with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hE_prop⟩
    have hfab0 : fa k₀ ≠ fb k₀ := (hE_prop k₀).1
    have hF_eq :
        Function.update
          (Function.update
            (Function.update (Function.update F (fa k₀) (F (fa k₀) + n)) (fb k₀) (F (fb k₀) + n))
            (fa k₀)
            (Function.update (Function.update F (fa k₀) (F (fa k₀) + n)) (fb k₀) (F (fb k₀) + n) (fa k₀) + 1))
          (fb k₀)
          (Function.update (Function.update F (fa k₀) (F (fa k₀) + n)) (fb k₀) (F (fb k₀) + n) (fb k₀) + 1) =
        Function.update (Function.update F (fa k₀) (F (fa k₀) + (n + 1))) (fb k₀) (F (fb k₀) + (n + 1)) := by
      funext t
      by_cases htb : t = fb k₀
      · subst htb; simp [Function.update_self, add_assoc]
      · by_cases hta : t = fa k₀
        · subst hta; simp [Function.update_of_ne hfab0, Function.update_self, add_assoc]
        · simp [Function.update_of_ne htb, Function.update_of_ne hta]
    have hbw_eq : Fin.snoc (fun i : Fin (nb + n) => if h : i.val < nb then bw ⟨i.val, h⟩ else 2) 2 =
        (fun i : Fin (nb + (n + 1)) => if h : i.val < nb then bw ⟨i.val, h⟩ else 2) := by
      funext i
      induction i using Fin.lastCases with
      | last => simp [show ¬ (nb + n < nb) by omega]
      | cast i0 => simp [Fin.snoc_castSucc]
    have hbc_eq : Fin.snoc (fun j : Fin (nc + n) => if h : j.val < nc then bc ⟨j.val, h⟩ else 2) 2 =
        (fun j : Fin (nc + (n + 1)) => if h : j.val < nc then bc ⟨j.val, h⟩ else 2) := by
      funext j
      induction j using Fin.lastCases with
      | last => simp [show ¬ (nc + n < nc) by omega]
      | cast j0 => simp [Fin.snoc_castSucc]
    have hwt_eq : Fin.snoc (fun (i : Fin (nb + n)) t => if h : i.val < nb then wTouch ⟨i.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀))
        (fun t => t = fa k₀ ∨ t = fb k₀) =
        (fun (i : Fin (nb + (n + 1))) t => if h : i.val < nb then wTouch ⟨i.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀)) := by
      funext i t
      induction i using Fin.lastCases with
      | last => simp [show ¬ (nb + n < nb) by omega]
      | cast i0 => simp [Fin.snoc_castSucc]
    have hct_eq : Fin.snoc (fun (j : Fin (nc + n)) t => if h : j.val < nc then cTouch ⟨j.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀))
        (fun t => t = fa k₀ ∨ t = fb k₀) =
        (fun (j : Fin (nc + (n + 1))) t => if h : j.val < nc then cTouch ⟨j.val, h⟩ t else (t = fa k₀ ∨ t = fb k₀)) := by
      funext j t
      induction j using Fin.lastCases with
      | last => simp [show ¬ (nc + n < nc) by omega]
      | cast j0 => simp [Fin.snoc_castSucc]
    have hec_eq : (fun k => Fin.castSucc (Fin.castLE (Nat.le_add_right nc n) (ec k))) =
        (fun k => Fin.castLE (Nat.le_add_right nc (n + 1)) (ec k)) := by
      funext k; exact Fin.ext rfl
    let adj₂ : Fin (nb + n + 1) → Fin (nc + n + 1) → Prop := fun i j =>
      i.lastCases
        (j.lastCases True (fun j0 => j0 = Fin.castLE (Nat.le_add_right nc n) (ec k₀)))
        (fun i0 => j.lastCases (i0 = ew₁ k₀)
          (fun j0 => adj₁ i0 j0 ∧ ¬ (i0 = ew₁ k₀ ∧ j0 = Fin.castLE (Nat.le_add_right nc n) (ec k₀))))
    let ew₂ : Fin p → Fin (nb + n + 1) :=
      Function.update (fun k => Fin.castSucc (ew₁ k)) k₀ (Fin.last (nb + n))
    rw [hF_eq, hbw_eq, hbc_eq, hwt_eq, hct_eq, hec_eq] at hstep
    have hd_eq : d + 2 * n + 2 = d + 2 * (n + 1) := by omega
    refine ⟨adj₂, ew₂, ?_, fun h0 => absurd h0 (Nat.succ_ne_zero n), ?_, ?_, ?_,
      fun h0 => absurd h0 (Nat.succ_ne_zero n),
      fun _ => by simp only [ew₂, Function.update_self]; exact Fin.ext (by simp),
      fun k hk => by simp only [ew₂, Function.update_of_ne hk, hew_ne k hk]; exact Fin.ext rfl,
      hd_eq ▸ hstep⟩
    · intro i j hij hnot
      have hcast_i : (Fin.castLE (Nat.le_add_right nb (n + 1)) i : Fin (nb + n + 1)) =
          Fin.castSucc (Fin.castLE (Nat.le_add_right nb n) i) := Fin.ext rfl
      have hcast_j : (Fin.castLE (Nat.le_add_right nc (n + 1)) j : Fin (nc + n + 1)) =
          Fin.castSucc (Fin.castLE (Nat.le_add_right nc n) j) := Fin.ext rfl
      change adj₂ _ _
      rw [hcast_i, hcast_j]
      simp only [adj₂, Fin.lastCases_castSucc]
      refine ⟨hadj_old i j hij hnot, ?_⟩
      rintro ⟨hi_eq, hj_eq⟩
      apply hnot
      refine ⟨?_, Fin.castLE_injective _ hj_eq⟩
      by_cases hn0 : n = 0
      · rw [hew1_0 hn0] at hi_eq; exact Fin.castLE_injective _ hi_eq
      · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
        rw [hew1_pos hpos] at hi_eq
        have hval := congrArg Fin.val hi_eq; dsimp at hval; have := i.isLt; omega
    · intro m hm
      by_cases hmn : m = n
      · subst hmn
        have hi : (⟨nb + m, by omega⟩ : Fin (nb + m + 1)) = Fin.last (nb + m) := Fin.ext rfl
        have hj : (⟨nc + m, by omega⟩ : Fin (nc + m + 1)) = Fin.last (nc + m) := Fin.ext rfl
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_last]
      · have hm_lt : m < n := by omega
        have hi : (⟨nb + m, by omega⟩ : Fin (nb + n + 1)) = Fin.castSucc ⟨nb + m, by omega⟩ := Fin.ext rfl
        have hj : (⟨nc + m, by omega⟩ : Fin (nc + n + 1)) = Fin.castSucc ⟨nc + m, by omega⟩ := Fin.ext rfl
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc]
        refine ⟨hadj_diag m hm_lt, ?_⟩
        rintro ⟨_, hj_eq⟩
        have hval := congrArg Fin.val hj_eq; dsimp at hval; have := (ec k₀).isLt; omega
    · intro m hm
      by_cases hmn : m + 1 = n
      · have hm_lt : m < n := by omega
        have hi : (⟨nb + m, by omega⟩ : Fin (nb + n + 1)) = Fin.castSucc ⟨nb + m, by omega⟩ := Fin.ext rfl
        have hj : (⟨nc + m + 1, by omega⟩ : Fin (nc + n + 1)) = Fin.last (nc + n) := Fin.ext (by dsimp; omega)
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc, Fin.lastCases_last]
        rw [hew1_pos (by omega)]; exact Fin.ext (by dsimp; omega)
      · have hm_lt : m + 1 < n := by omega
        have hi : (⟨nb + m, by omega⟩ : Fin (nb + n + 1)) = Fin.castSucc ⟨nb + m, by omega⟩ := Fin.ext rfl
        have hj : (⟨nc + m + 1, by omega⟩ : Fin (nc + n + 1)) = Fin.castSucc ⟨nc + m + 1, by omega⟩ := Fin.ext rfl
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc]
        refine ⟨hadj_next m hm_lt, ?_⟩
        rintro ⟨_, hj_eq⟩
        have hval := congrArg Fin.val hj_eq; dsimp at hval; have := (ec k₀).isLt; omega
    · intro _
      refine ⟨?_, ?_⟩
      · by_cases hn0 : n = 0
        · subst hn0
          have hi : (Fin.castLE (Nat.le_add_right nb 1) (ew k₀) : Fin (nb + 0 + 1)) =
              Fin.castSucc (Fin.castLE (Nat.le_add_right nb 0) (ew k₀)) := Fin.ext rfl
          have hj : (⟨nc, by omega⟩ : Fin (nc + 0 + 1)) = Fin.last (nc + 0) := Fin.ext rfl
          change adj₂ _ _
          rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc, Fin.lastCases_last]
          exact (hew1_0 rfl).symm
        · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
          have hi : (Fin.castLE (Nat.le_add_right nb (n + 1)) (ew k₀) : Fin (nb + n + 1)) =
              Fin.castSucc (Fin.castLE (Nat.le_add_right nb n) (ew k₀)) := Fin.ext rfl
          have hj : (⟨nc, by omega⟩ : Fin (nc + n + 1)) = Fin.castSucc ⟨nc, by omega⟩ := Fin.ext rfl
          change adj₂ _ _
          rw [hi, hj]; simp only [adj₂, Fin.lastCases_castSucc]
          refine ⟨(hadj_ends hpos).1, ?_⟩
          rintro ⟨_, hj_eq⟩
          have hval := congrArg Fin.val hj_eq; dsimp at hval; have := (ec k₀).isLt; omega
      · have hi : (⟨nb + (n + 1) - 1, by omega⟩ : Fin (nb + n + 1)) = Fin.last (nb + n) := Fin.ext rfl
        have hj : (Fin.castLE (Nat.le_add_right nc (n + 1)) (ec k₀) : Fin (nc + n + 1)) =
            Fin.castSucc (Fin.castLE (Nat.le_add_right nc n) (ec k₀)) := Fin.ext rfl
        change adj₂ _ _
        rw [hi, hj]; simp only [adj₂, Fin.lastCases_last, Fin.lastCases_castSucc]

private lemma d2_facesState :
    HasFacesState 2 4 0 2 2 ![2, 2] (fun _ => 2) (fun _ => 2)
      (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) 0 0 := by
  let x : Perm (Fin 4) := swap 0 2 * swap 1 3
  let y : Perm (Fin 4) := swap 0 1 * swap 2 3
  let z : Perm (Fin 4) := swap 0 3 * swap 1 2
  have hxyz : x * y * z = 1 := by decide
  refine ⟨x, y, z, ![0, 1], ![0, 2], ![0, 1], hxyz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hy : y ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 4))) := Subgroup.subset_closure (by simp)
    have hz : z ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 4))) := Subgroup.subset_closure (by simp)
    have h0 : ∀ v : Fin 4, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 4))), g 0 = v := by
      intro v; fin_cases v
      · exact ⟨1, Subgroup.one_mem _, rfl⟩
      · exact ⟨y, hy, by decide⟩
      · exact ⟨z * y, Subgroup.mul_mem _ hz hy, by decide⟩
      · exact ⟨z, hz, by decide⟩
    rcases h0 i with ⟨g1, hg1, h1⟩; rcases h0 j with ⟨g2, hg2, h2⟩
    exact ⟨g2 * g1⁻¹, Subgroup.mul_mem _ hg2 (Subgroup.inv_mem _ hg1), by simp [← h1, h2]⟩
  · decide
  · intro t; fin_cases t <;> decide
  · intro t₁ t₂ hne; fin_cases t₁ <;> fin_cases t₂ <;> first | exact absurd rfl hne | decide
  · intro i; fin_cases i <;> decide
  · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hne | decide
  · intro j; fin_cases j <;> decide
  · intro j₁ j₂ hne; fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide
  · decide
  · decide
  · intro i t _; fin_cases i <;> fin_cases t
    · exact ⟨1, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨3, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
    · exact ⟨2, ⟨0, rfl⟩, ⟨1, by decide⟩⟩
  · intro j t _; fin_cases j <;> fin_cases t
    · exact ⟨3, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨1, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨2, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
  · intro i j _; fin_cases i <;> fin_cases j
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨1, ⟨1, by decide⟩, ⟨0, rfl⟩⟩
    · exact ⟨3, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
    · exact ⟨2, ⟨0, rfl⟩, ⟨1, by decide⟩⟩

private lemma d3_facesState :
    HasFacesState 2 6 0 3 3 ![3, 3] (fun _ => 2) (fun _ => 2)
      (fun _ _ => True) (fun _ _ => True)
      (fun i j => j.val = i.val ∨ j.val = (i.val + 1) % 3) 0 0 := by
  let x : Perm (Fin 6) := swap 0 2 * swap 2 4 * swap 1 5 * swap 5 3
  let y : Perm (Fin 6) := swap 0 1 * swap 2 3 * swap 4 5
  let z : Perm (Fin 6) := swap 0 5 * swap 1 2 * swap 3 4
  have hxyz : x * y * z = 1 := by decide
  refine ⟨x, y, z, ![0, 1], ![0, 2, 4], ![0, 1, 3], hxyz, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have hx : x ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 6))) := Subgroup.subset_closure (by simp)
    have hy : y ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 6))) := Subgroup.subset_closure (by simp)
    have h0 : ∀ v : Fin 6, ∃ g ∈ Subgroup.closure ({x, y, z} : Set (Perm (Fin 6))), g 0 = v := by
      intro v; fin_cases v
      · exact ⟨1, Subgroup.one_mem _, rfl⟩
      · exact ⟨y, hy, by decide⟩
      · exact ⟨x, hx, by decide⟩
      · exact ⟨y * x, Subgroup.mul_mem _ hy hx, by decide⟩
      · exact ⟨x ^ 2, Subgroup.pow_mem _ hx 2, by decide⟩
      · exact ⟨y * x ^ 2, Subgroup.mul_mem _ hy (Subgroup.pow_mem _ hx 2), by decide⟩
    rcases h0 i with ⟨g1, hg1, h1⟩; rcases h0 j with ⟨g2, hg2, h2⟩
    exact ⟨g2 * g1⁻¹, Subgroup.mul_mem _ hg2 (Subgroup.inv_mem _ hg1), by simp [← h1, h2]⟩
  · decide
  · intro t; fin_cases t <;> decide
  · intro t₁ t₂ hne; fin_cases t₁ <;> fin_cases t₂ <;> first | exact absurd rfl hne | decide
  · intro i; fin_cases i <;> decide
  · intro i₁ i₂ hne; fin_cases i₁ <;> fin_cases i₂ <;> first | exact absurd rfl hne | decide
  · intro j; fin_cases j <;> decide
  · intro j₁ j₂ hne; fin_cases j₁ <;> fin_cases j₂ <;> first | exact absurd rfl hne | decide
  · decide
  · decide
  · intro i t _; fin_cases i <;> fin_cases t
    · exact ⟨1, ⟨1, by decide⟩, ⟨0, by decide⟩⟩
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨3, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
    · exact ⟨2, ⟨0, rfl⟩, ⟨2, by decide⟩⟩
    · exact ⟨5, ⟨1, by decide⟩, ⟨2, by decide⟩⟩
    · exact ⟨4, ⟨0, rfl⟩, ⟨1, by decide⟩⟩
  · intro j t _; fin_cases j <;> fin_cases t
    · exact ⟨5, ⟨1, by decide⟩, ⟨2, by decide⟩⟩
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨1, ⟨0, rfl⟩, ⟨0, by decide⟩⟩
    · exact ⟨2, ⟨1, by decide⟩, ⟨2, by decide⟩⟩
    · exact ⟨3, ⟨0, rfl⟩, ⟨1, by decide⟩⟩
    · exact ⟨4, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
    · exact ⟨0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨1, ⟨1, by decide⟩, ⟨0, rfl⟩⟩
    · exact ⟨2, ⟨0, rfl⟩, ⟨1, by decide⟩⟩
    · exact ⟨3, ⟨1, by decide⟩, ⟨0, rfl⟩⟩
    · exact ⟨5, ⟨1, by decide⟩, ⟨1, by decide⟩⟩
    · exact ⟨4, ⟨0, rfl⟩, ⟨1, by decide⟩⟩

private lemma fig8_facesState {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    HasFacesState 3 (2 * (k₁ + k₂)) 0 (k₁ + k₂ - 1) (k₁ + k₂)
      ![k₁, k₂, k₁ + k₂]
      (fun i => if i.val = 0 then 4 else 2) (fun _ => 2)
      (fun i t => i.val = 0 ∨ (i.val < k₁ ∧ (t.val = 0 ∨ t.val = 2)) ∨
        (k₁ ≤ i.val ∧ (t.val = 1 ∨ t.val = 2)))
      (fun _ _ => False) (fun _ _ => False) 0 0 := by
  rcases subState_iter (k₁ - 1) subState_F11 (0 : Fin 2) with
    ⟨_, _, _, _, _, _, _, _, _, _, hst1⟩
  rcases subState_iter (k₂ - 1) hst1 (1 : Fin 2) with
    ⟨_, _, _, _, _, _, _, _, _, _, hst2⟩
  have hfs := subState_to_facesState hst2
  have hnb : 1 + (k₁ - 1) + (k₂ - 1) = k₁ + k₂ - 1 := by omega
  have hnc : 2 + (k₁ - 1) + (k₂ - 1) = k₁ + k₂ := by omega
  have hweak := facesState_congr (d' := 2 * (k₁ + k₂))
    (F' := ![k₁, k₂, k₁ + k₂])
    (bw' := fun i => if i.val = 0 then 4 else 2)
    (bc' := fun _ => 2)
    (wTouch' := fun (i : Fin (1 + (k₁ - 1) + (k₂ - 1))) (t : Fin 3) =>
      i.val = 0 ∨ (i.val < k₁ ∧ (t.val = 0 ∨ t.val = 2)) ∨ (k₁ ≤ i.val ∧ (t.val = 1 ∨ t.val = 2)))
    (cTouch' := fun _ _ => False) (adj' := fun _ _ => False)
    (by omega)
    (by funext t; fin_cases t <;> simp <;> omega)
    (by funext i; dsimp only; by_cases hi : i.val = 0
        · simp [hi]
        · simp only [hi, ↓reduceIte]; split_ifs <;> first | rfl | omega)
    (by funext j; dsimp only; split_ifs with h1 h2
        · have : j.val = 0 ∨ j.val = 1 := by omega
          rcases this with hj | hj <;> simp [hj]
        · rfl
        · rfl)
    (fun i t ht => by
      dsimp only
      by_cases h1 : i.val < 1 + (k₁ - 1)
      · rw [dif_pos h1]
        by_cases h2 : i.val < 1
        · rw [dif_pos h2]; trivial
        · rw [dif_neg h2]
          rcases ht with h0 | ⟨_, h02⟩ | ⟨hge, _⟩
          · omega
          · fin_cases t <;> simp at h02 ⊢
          · omega
      · rw [dif_neg h1]
        rcases ht with h0 | ⟨hlt, _⟩ | ⟨_, h12⟩
        · omega
        · omega
        · fin_cases t <;> simp at h12 ⊢)
    (fun _ _ h => False.elim h) (fun _ _ h => False.elim h) hfs
  have hcast : ∀ (nb' nc' : ℕ), 1 + (k₁ - 1) + (k₂ - 1) = nb' → 2 + (k₁ - 1) + (k₂ - 1) = nc' →
      HasFacesState 3 (2 * (k₁ + k₂)) 0 nb' nc'
        ![k₁, k₂, k₁ + k₂]
        (fun i => if i.val = 0 then 4 else 2) (fun _ => 2)
        (fun i t => i.val = 0 ∨ (i.val < k₁ ∧ (t.val = 0 ∨ t.val = 2)) ∨
          (k₁ ≤ i.val ∧ (t.val = 1 ∨ t.val = 2)))
        (fun _ _ => False) (fun _ _ => False) 0 0 := by
    rintro _ _ rfl rfl; exact hweak
  exact hcast (k₁ + k₂ - 1) (k₁ + k₂) hnb hnc

private lemma thetaWW_facesState {e₁ e₂ e₃ : ℕ} (he₁ : 1 ≤ e₁) (he₂ : 1 ≤ e₂) (he₃ : 1 ≤ e₃) :
    HasFacesState 3 (2 * (e₁ + e₂ + e₃)) 0 (e₁ + e₂ + e₃ - 1) (e₁ + e₂ + e₃)
      ![e₁ + e₃, e₁ + e₂, e₂ + e₃]
      (fun i => if i.val < 2 then 3 else 2) (fun _ => 2)
      (fun i t => i.val < 2 ∨
        (i.val < 1 + e₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (1 + e₁ ≤ i.val ∧ i.val < e₁ + e₂ ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (e₁ + e₂ ≤ i.val ∧ (t.val = 2 ∨ t.val = 0)))
      (fun _ _ => False) (fun _ _ => False) 0 0 := by
  rcases subState_iter (e₁ - 1) subState_ThetaWW111 (0 : Fin 3) with ⟨_, _, _, _, _, _, _, _, _, _, hst1⟩
  rcases subState_iter (e₂ - 1) hst1 (1 : Fin 3) with ⟨_, _, _, _, _, _, _, _, _, _, hst2⟩
  rcases subState_iter (e₃ - 1) hst2 (2 : Fin 3) with ⟨_, _, _, _, _, _, _, _, _, _, hst3⟩
  have hfs := subState_to_facesState hst3
  have hnb : 2 + (e₁ - 1) + (e₂ - 1) + (e₃ - 1) = e₁ + e₂ + e₃ - 1 := by omega
  have hnc : 3 + (e₁ - 1) + (e₂ - 1) + (e₃ - 1) = e₁ + e₂ + e₃ := by omega
  have hweak := facesState_congr (d' := 2 * (e₁ + e₂ + e₃))
    (F' := ![e₁ + e₃, e₁ + e₂, e₂ + e₃])
    (bw' := fun i => if i.val < 2 then 3 else 2)
    (bc' := fun _ => 2)
    (wTouch' := fun (i : Fin (2 + (e₁ - 1) + (e₂ - 1) + (e₃ - 1))) (t : Fin 3) =>
      i.val < 2 ∨
        (i.val < 1 + e₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
        (1 + e₁ ≤ i.val ∧ i.val < e₁ + e₂ ∧ (t.val = 1 ∨ t.val = 2)) ∨
        (e₁ + e₂ ≤ i.val ∧ (t.val = 2 ∨ t.val = 0)))
    (cTouch' := fun _ _ => False) (adj' := fun _ _ => False)
    (by omega)
    (by funext t; fin_cases t <;> simp <;> omega)
    (by funext i; dsimp only; split_ifs with h3 h2 h1
        · have : i.val = 0 ∨ i.val = 1 := by omega
          rcases this with hi | hi <;> simp [hi]
        · rfl
        · omega
        · rfl
        · omega
        · rfl)
    (by funext j; dsimp only; split_ifs with h3 h2 h1
        · have : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
          rcases this with hj | hj | hj <;> simp [hj]
        · rfl
        · rfl
        · rfl)
    (fun i t ht => by
      dsimp only
      by_cases h3 : i.val < 2 + (e₁ - 1) + (e₂ - 1)
      · rw [dif_pos h3]
        by_cases h2 : i.val < 2 + (e₁ - 1)
        · rw [dif_pos h2]
          by_cases h1 : i.val < 2
          · rw [dif_pos h1]; trivial
          · rw [dif_neg h1]
            rcases ht with h0 | ⟨_, h01⟩ | ⟨hge, _, _⟩ | ⟨hge, _⟩
            · omega
            · fin_cases t <;> simp at h01 ⊢
            · omega
            · omega
        · rw [dif_neg h2]
          rcases ht with h0 | ⟨hlt, _⟩ | ⟨_, _, h12⟩ | ⟨hge, _⟩
          · omega
          · omega
          · fin_cases t <;> simp at h12 ⊢
          · omega
      · rw [dif_neg h3]
        rcases ht with h0 | ⟨hlt, _⟩ | ⟨_, hlt, _⟩ | ⟨_, h20⟩
        · omega
        · omega
        · omega
        · fin_cases t <;> simp at h20 ⊢)
    (fun _ _ h => False.elim h) (fun _ _ h => False.elim h) hfs
  have hcast : ∀ (nb' nc' : ℕ), 2 + (e₁ - 1) + (e₂ - 1) + (e₃ - 1) = nb' →
      3 + (e₁ - 1) + (e₂ - 1) + (e₃ - 1) = nc' →
      HasFacesState 3 (2 * (e₁ + e₂ + e₃)) 0 nb' nc'
        ![e₁ + e₃, e₁ + e₂, e₂ + e₃]
        (fun i => if i.val < 2 then 3 else 2) (fun _ => 2)
        (fun i t => i.val < 2 ∨
          (i.val < 1 + e₁ ∧ (t.val = 0 ∨ t.val = 1)) ∨
          (1 + e₁ ≤ i.val ∧ i.val < e₁ + e₂ ∧ (t.val = 1 ∨ t.val = 2)) ∨
          (e₁ + e₂ ≤ i.val ∧ (t.val = 2 ∨ t.val = 0)))
        (fun _ _ => False) (fun _ _ => False) 0 0 := by
    rintro _ _ rfl rfl; exact hweak
  exact hcast (e₁ + e₂ + e₃ - 1) (e₁ + e₂ + e₃) hnb hnc

private lemma hall3_split {P1 P2 P3 S0 D0 D1 D2 : ℕ}
    (hsum : P1 + P2 + P3 + S0 = D0 + D1 + D2)
    (h1 : P1 ≤ D0 + D2) (h2 : P2 ≤ D0 + D1) (h3 : P3 ≤ D1 + D2) :
    ∃ x10 x20 x31 s0 s1 s2 : ℕ,
      x10 ≤ P1 ∧ x20 ≤ P2 ∧ x31 ≤ P3 ∧
      s0 + s1 + s2 = S0 ∧
      x10 + x20 + s0 = D0 ∧
      (P2 - x20) + x31 + s1 = D1 ∧
      (P1 - x10) + (P3 - x31) + s2 = D2 := by
  let x10 := min (min P1 D0) (D0 + D1 - P2)
  have hx10_le1 : x10 ≤ P1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hx10_leD0 : x10 ≤ D0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hx10_leP2 : x10 ≤ D0 + D1 - P2 := min_le_right _ _
  have hx10_ge1 : P1 ≤ D2 + x10 := by
    have : x10 = P1 ∨ x10 = D0 ∨ x10 = D0 + D1 - P2 := by
      rcases min_choice (min P1 D0) (D0 + D1 - P2) with h | h
      · rcases min_choice P1 D0 with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr h)
    clear * - this hsum h1 h2 h3; omega
  have hx10_ge2 : P1 + P3 ≤ D1 + D2 + x10 := by
    have : x10 = P1 ∨ x10 = D0 ∨ x10 = D0 + D1 - P2 := by
      rcases min_choice (min P1 D0) (D0 + D1 - P2) with h | h
      · rcases min_choice P1 D0 with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr h)
    clear * - this hsum h1 h2 h3; omega
  let x20 := min P2 (D0 - x10)
  have hx20_le2 : x20 ≤ P2 := min_le_left _ _
  have hx20_leD0 : x20 ≤ D0 - x10 := min_le_right _ _
  let x31 := P1 + P3 - D2 - x10
  have hx31_le3 : x31 ≤ P3 := by clear * - hx10_ge1; omega
  have hP2_x20 : P2 - x20 + x31 ≤ D1 := by
    have : x20 = P2 ∨ x20 = D0 - x10 := min_choice P2 (D0 - x10)
    clear * - this hsum h1 h2 h3 hx10_le1 hx10_leD0 hx10_leP2 hx10_ge1 hx10_ge2; omega
  refine ⟨x10, x20, x31,
    D0 - (x10 + x20), D1 - ((P2 - x20) + x31), D2 - ((P1 - x10) + (P3 - x31)),
    hx10_le1, hx20_le2, hx31_le3, ?_, ?_, ?_, ?_⟩
  · clear * - hsum hx10_le1 hx10_leD0 hx20_le2 hx20_leD0 hx31_le3 hP2_x20 hx10_ge1; omega
  · clear * - hx10_leD0 hx20_leD0; omega
  · clear * - hP2_x20; omega
  · clear * - hx10_le1 hx31_le3 hx10_ge1; omega

private lemma a_split_r3 {d : ℕ} {a : Multiset ℕ}
    (ha : Branch d a) (ha4 : 4 ≤ a.card)
    (hr3 : (a.filter (2 ≤ ·)).card = 3) (h2le1 : a.count 2 ≤ 1) :
    ∃ p q t s : ℕ, 2 ≤ p ∧ p ≤ q ∧ 3 ≤ q ∧ q ≤ t ∧ 1 ≤ s ∧
      a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      p + q + t + s = d ∧ a.card = s + 3 := by
  have hpart : a = a.filter (2 ≤ ·) + a.filter (fun x => ¬ 2 ≤ x) :=
    (Multiset.filter_add_not (2 ≤ ·) a).symm
  have hones : a.filter (fun x => ¬ 2 ≤ x) = Multiset.replicate (a.count 1) 1 := by
    apply Multiset.ext.mpr; intro k
    rw [Multiset.count_filter, Multiset.count_replicate]
    by_cases hk : k = 1
    · subst hk; simp
    · by_cases hk0 : k = 0
      · subst hk0; simp [Multiset.count_eq_zero.mpr (fun hm => by have := ha.1 0 hm; omega)]
      · simp [show ¬ ¬ 2 ≤ k by omega, show (1 : ℕ) ≠ k by omega]
  set F := a.filter (2 ≤ ·)
  set L := F.sort (· ≤ ·)
  have hL_coe : (L : Multiset ℕ) = F := F.sort_eq (· ≤ ·)
  have hL_len : L.length = 3 := by rw [← Multiset.coe_card, hL_coe, hr3]
  have hL_sort : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  rcases List.length_eq_three.mp hL_len with ⟨p, q, t, hL_eq⟩
  rw [hL_eq] at hL_sort hL_coe
  have hpq : p ≤ q := (List.pairwise_cons.mp hL_sort).1 q (by simp)
  have hqt : q ≤ t := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_sort).2).1 t (by simp)
  have hF_eq : F = {p, q, t} := by rw [← hL_coe]; rfl
  have hp_in_F : p ∈ F := by rw [hF_eq]; simp
  have hp2 : 2 ≤ p := (Multiset.mem_filter.mp hp_in_F).2
  have ha_eq : a = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate (a.count 1) 1 := by
    conv_lhs => rw [hpart, hones, hF_eq]
    simp only [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
  have hcard : a.card = a.count 1 + 3 := by
    have := congrArg Multiset.card ha_eq
    simp only [Multiset.card_cons, Multiset.card_replicate] at this
    omega
  have hsum : p + q + t + a.count 1 = d := by
    have := congrArg Multiset.sum ha_eq
    simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one, ha.2.1] at this
    omega
  have hq3 : 3 ≤ q := by
    by_contra hqlt
    have hp_eq : p = 2 := by omega
    have hq_eq : q = 2 := by omega
    have hc2 : 2 ≤ a.count 2 := by
      rw [ha_eq, hp_eq, hq_eq, Multiset.count_cons_self, Multiset.count_cons_self]; omega
    omega
  exact ⟨p, q, t, a.count 1, hp2, hpq, hq3, hqt, by omega, ha_eq, hsum, hcard⟩

private lemma facesState_d2_digons {d s k eb₀ eb₁ ec₀ ec₁ : ℕ} {F bw bc : Fin 2 → ℕ}
    {wTouch cTouch : Fin 2 → Fin 2 → Prop} {b_ext c_ext : Multiset ℕ}
    (heb : eb₀ + eb₁ = k) (hec : ec₀ + ec₁ = k)
    (h : HasFacesState 2 d s 2 2 F bw bc wTouch cTouch (fun _ _ => True) b_ext c_ext) :
    HasFacesState 2 (d + k) (s + k) 2 2 F
      ![bw 0 + eb₀, bw 1 + eb₁] ![bc 0 + ec₀, bc 1 + ec₁]
      wTouch cTouch (fun _ _ => True) b_ext c_ext := by
  let k00 := min eb₀ ec₀
  let k01 := eb₀ - k00
  let k10 := ec₀ - k00
  let k11 := eb₁ - k10
  have h1 := facesState_add_digons k00 h 0 0 trivial
  have h2 := facesState_add_digons k01 h1 0 1 trivial
  have h3 := facesState_add_digons k10 h2 1 0 trivial
  have h4 := facesState_add_digons k11 h3 1 1 trivial
  have hs_eq : s + k00 + k01 + k10 + k11 = s + k := by omega
  have hbw_eq : Function.update (Function.update (Function.update (Function.update bw
      0 (bw 0 + k00)) 0 (Function.update bw 0 (bw 0 + k00) 0 + k01))
      1 (Function.update (Function.update bw 0 (bw 0 + k00)) 0
        (Function.update bw 0 (bw 0 + k00) 0 + k01) 1 + k10))
      1 (Function.update (Function.update (Function.update bw 0 (bw 0 + k00)) 0
        (Function.update bw 0 (bw 0 + k00) 0 + k01)) 1
        (Function.update (Function.update bw 0 (bw 0 + k00)) 0
          (Function.update bw 0 (bw 0 + k00) 0 + k01) 1 + k10) 1 + k11) =
      ![bw 0 + eb₀, bw 1 + eb₁] := by
    funext i; fin_cases i <;> simp <;> omega
  have hbc_eq : Function.update (Function.update (Function.update (Function.update bc
      0 (bc 0 + k00)) 1 (Function.update bc 0 (bc 0 + k00) 1 + k01))
      0 (Function.update (Function.update bc 0 (bc 0 + k00)) 1
        (Function.update bc 0 (bc 0 + k00) 1 + k01) 0 + k10))
      1 (Function.update (Function.update (Function.update bc 0 (bc 0 + k00)) 1
        (Function.update bc 0 (bc 0 + k00) 1 + k01)) 0
        (Function.update (Function.update bc 0 (bc 0 + k00)) 1
          (Function.update bc 0 (bc 0 + k00) 1 + k01) 0 + k10) 1 + k11) =
      ![bc 0 + ec₀, bc 1 + ec₁] := by
    funext j; fin_cases j <;> simp <;> omega
  rw [hs_eq, hbw_eq, hbc_eq] at h4
  exact facesState_cast (by omega) h4

private lemma facesState_d3_digons {d s k eb₀ eb₁ eb₂ ec₀ ec₁ ec₂ : ℕ}
    {F : Fin 2 → ℕ} {bw bc : Fin 3 → ℕ} {wTouch cTouch : Fin 3 → Fin 2 → Prop}
    {b_ext c_ext : Multiset ℕ}
    (heb : eb₀ + eb₁ + eb₂ = k) (hec : ec₀ + ec₁ + ec₂ = k)
    (h02 : eb₀ + ec₂ ≤ k) (h10 : eb₁ + ec₀ ≤ k) (h21 : eb₂ + ec₁ ≤ k)
    (h : HasFacesState 2 d s 3 3 F bw bc wTouch cTouch
      (fun i j => j.val = i.val ∨ j.val = (i.val + 1) % 3) b_ext c_ext) :
    HasFacesState 2 (d + k) (s + k) 3 3 F
      ![bw 0 + eb₀, bw 1 + eb₁, bw 2 + eb₂] ![bc 0 + ec₀, bc 1 + ec₁, bc 2 + ec₂]
      wTouch cTouch (fun i j => j.val = i.val ∨ j.val = (i.val + 1) % 3) b_ext c_ext := by
  rcases hall3_split (P1 := eb₂) (P2 := eb₀) (P3 := eb₁) (S0 := 0) (D0 := ec₀) (D1 := ec₁) (D2 := ec₂)
    (by omega) (by omega) (by omega) (by omega) with
    ⟨x20, x00, x11, s0, s1, s2, hx20, hx00, hx11, hs012, hD0, hD1, hD2⟩
  have h1 := facesState_add_digons x00 h 0 0 (by decide)
  have h2 := facesState_add_digons (eb₀ - x00) h1 0 1 (by decide)
  have h3 := facesState_add_digons x11 h2 1 1 (by decide)
  have h4 := facesState_add_digons (eb₁ - x11) h3 1 2 (by decide)
  have h5 := facesState_add_digons x20 h4 2 0 (by decide)
  have h6 := facesState_add_digons (eb₂ - x20) h5 2 2 (by decide)
  have hs_eq : s + x00 + (eb₀ - x00) + x11 + (eb₁ - x11) + x20 + (eb₂ - x20) = s + k := by omega
  rw [hs_eq] at h6
  exact facesState_congr (by omega) rfl
    (by funext i; fin_cases i <;> simp <;> omega)
    (by funext j; fin_cases j <;> simp <;> omega)
    (fun _ _ ht => ht) (fun _ _ ht => ht) (fun _ _ ha => ha) h6

private lemma facesState_attach_digon_C_iter (k : ℕ) {r d s nb nc v : ℕ} (hv : 1 ≤ v)
    {F : Fin r → ℕ} {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) :
    HasFacesState r (d + k * v) (s + k * (v - 1)) nb nc
      (Function.update F t₀ (F t₀ + k))
      (Function.update bw i₀ (bw i₀ + k * v)) bc
      wTouch cTouch adj b_ext (Multiset.replicate k v + c_ext) := by
  induction k with
  | zero => simpa [Function.update_eq_self] using h
  | succ k ih =>
    have h1 := facesState_attach_digon_C hv ih i₀ t₀ hit
    have hF : Function.update (Function.update F t₀ (F t₀ + k)) t₀
        (Function.update F t₀ (F t₀ + k) t₀ + 1) = Function.update F t₀ (F t₀ + (k + 1)) := by
      simp [Function.update_self, Function.update_idem, add_assoc]
    have hbw : Function.update (Function.update bw i₀ (bw i₀ + k * v)) i₀
        (Function.update bw i₀ (bw i₀ + k * v) i₀ + v) =
        Function.update bw i₀ (bw i₀ + (k + 1) * v) := by
      rw [Function.update_self, Function.update_idem]
      congr 1; ring
    have hrep : ({v} : Multiset ℕ) + (Multiset.replicate k v + c_ext) =
        Multiset.replicate (k + 1) v + c_ext := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    have hs : s + k * (v - 1) + (v - 1) = s + (k + 1) * (v - 1) := by ring
    rw [hF, hbw, hrep, hs] at h1
    exact facesState_cast (by ring) h1

private lemma facesState_add_c1 {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) :
    HasFacesState r (d + 1) s nb nc
      (Function.update F t₀ (F t₀ + 1))
      (Function.update bw i₀ (bw i₀ + 1)) bc
      wTouch cTouch adj b_ext ({1} + c_ext) :=
  facesState_attach_digon_C (y := 1) le_rfl h i₀ t₀ hit

private lemma facesState_add_b1 {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (j₀ : Fin nc) (t₀ : Fin r) (hjt : cTouch j₀ t₀) :
    HasFacesState r (d + 1) s nb nc
      (Function.update F t₀ (F t₀ + 1))
      bw (Function.update bc j₀ (bc j₀ + 1))
      wTouch cTouch adj ({1} + b_ext) c_ext :=
  facesState_attach_digon_W (x := 1) le_rfl h j₀ t₀ hjt

private lemma ofFn_one_add (F : Fin 1 → ℕ) (a : ℕ) (M : Multiset ℕ) (h0 : F 0 = a) :
    (List.ofFn F : Multiset ℕ) + M = a ::ₘ M := by
  have hL : List.ofFn F = [a] := by
    rw [List.ofFn_succ, List.ofFn_zero]; exact congrArg₂ List.cons h0 rfl
  rw [hL, multiset_coe_cons_eq, Multiset.coe_nil, Multiset.cons_add, Multiset.zero_add]

private lemma ofFn_two_add (F : Fin 2 → ℕ) (a b : ℕ) (M : Multiset ℕ)
    (h0 : F 0 = a) (h1 : F 1 = b) :
    (List.ofFn F : Multiset ℕ) + M = a ::ₘ b ::ₘ M := by
  have hL : List.ofFn F = [a, b] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    exact congrArg₂ List.cons h0 (congrArg₂ List.cons h1 rfl)
  rw [hL, multiset_coe_cons_eq, multiset_coe_cons_eq, Multiset.coe_nil,
    Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]

private lemma ofFn_three_add (F : Fin 3 → ℕ) (a b c : ℕ) (M : Multiset ℕ)
    (h0 : F 0 = a) (h1 : F 1 = b) (h2 : F 2 = c) :
    (List.ofFn F : Multiset ℕ) + M = a ::ₘ b ::ₘ c ::ₘ M := by
  have hL : List.ofFn F = [a, b, c] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    exact congrArg₂ List.cons h0 (congrArg₂ List.cons h1 (congrArg₂ List.cons h2 rfl))
  rw [hL, multiset_coe_cons_eq, multiset_coe_cons_eq, multiset_coe_cons_eq, Multiset.coe_nil,
    Multiset.cons_add, Multiset.cons_add, Multiset.cons_add, Multiset.zero_add]

private lemma d3_attach_pair31 :
    HasFacesState 2 9 1 3 3 ![3, 5] ![4, 2, 2] ![2, 2, 2]
      (fun _ _ => True) (fun _ _ => True)
      (fun i j => j.val = i.val ∨ j.val = (i.val + 1) % 3) {1} {3} := by
  have h1 := facesState_add_black_leaf d3_facesState 0 1 trivial
  have h2 := facesState_add_digons 1 h1 0 (Fin.last 3) rfl
  have h3 := facesState_add_white_leaf h2 (Fin.last 3) 1 rfl
  have h4 := facesState_trim (nb₀ := 3) (nc₀ := 3) (by omega) (by omega) h3
  have hcast : ∀ i : Fin 3, Fin.castLE (by omega : 3 ≤ 4) i = Fin.castSucc i := fun _ => Fin.ext rfl
  have h5 := facesState_congr (d' := 9) (F' := ![3, 5]) (bw' := ![4, 2, 2]) (bc' := ![2, 2, 2])
    (wTouch' := fun _ _ => True) (cTouch' := fun _ _ => True)
    (adj' := fun i j => j.val = i.val ∨ j.val = (i.val + 1) % 3)
    rfl
    (by funext t; fin_cases t <;> rfl)
    (by funext i; rw [hcast i, Fin.snoc_castSucc]; fin_cases i <;> rfl)
    (by funext j; rw [hcast j]; fin_cases j <;> decide)
    (fun i t _ => by rw [hcast i, Fin.snoc_castSucc]; trivial)
    (fun j t _ => by rw [hcast j, Fin.snoc_castSucc]; trivial)
    (fun i j hij => by rw [hcast i, hcast j, Fin.lastCases_castSucc, Fin.lastCases_castSucc]; exact hij)
    h4
  have hb_e : (List.ofFn (fun i : Fin (4 - 3) =>
      Fin.snoc (α := fun _ => ℕ) (Function.update (Function.update (fun _ : Fin 3 => (2 : ℕ)) 0 (2 + 1)) 0
        (Function.update (fun _ : Fin 3 => (2 : ℕ)) 0 (2 + 1) 0 + 1)) 1 ⟨3 + i.val, by omega⟩) : List ℕ) = [1] := by
    decide
  have hc_e : (List.ofFn (fun j : Fin (4 - 3) =>
      Function.update (Function.update (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin 3 => (2 : ℕ)) 1) (Fin.last 3)
        (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin 3 => (2 : ℕ)) 1 (Fin.last 3) + 1)) (Fin.last 3)
        (Function.update (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin 3 => (2 : ℕ)) 1) (Fin.last 3)
          (Fin.snoc (α := fun _ => ℕ) (fun _ : Fin 3 => (2 : ℕ)) 1 (Fin.last 3) + 1) (Fin.last 3) + 1)
        ⟨3 + j.val, by omega⟩) : List ℕ) = [3] := by
    decide
  rw [hb_e, hc_e] at h5
  simpa using h5

private lemma facesState_attach_d3_C_pair {d s v a0 a1 : ℕ} (hv : 1 ≤ v) (i₀ : Fin 3)
    {F : Fin 2 → ℕ} {bw bc : Fin 3 → ℕ} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState 2 d s 3 3 F bw bc (fun _ _ => True) (fun _ _ => True)
      (fun i j => j.val = i.val ∨ j.val = (i.val + 1) % 3) b_ext c_ext) :
    HasFacesState 2 (d + (a0 + a1) * v) (s + (a0 + a1) * (v - 1)) 3 3
      ![F 0 + a0, F 1 + a1] (Function.update bw i₀ (bw i₀ + (a0 + a1) * v)) bc
      (fun _ _ => True) (fun _ _ => True)
      (fun i j => j.val = i.val ∨ j.val = (i.val + 1) % 3) b_ext
      (Multiset.replicate (a0 + a1) v + c_ext) := by
  have h1 := facesState_attach_digon_C_iter a0 hv h i₀ 0 trivial
  have h2 := facesState_attach_digon_C_iter a1 hv h1 i₀ 1 trivial
  have hs : s + a0 * (v - 1) + a1 * (v - 1) = s + (a0 + a1) * (v - 1) := by ring
  have hc : Multiset.replicate a1 v + (Multiset.replicate a0 v + c_ext) =
      Multiset.replicate (a0 + a1) v + c_ext := by
    rw [← add_assoc, add_comm (Multiset.replicate a1 v), ← Multiset.replicate_add]
  rw [hs, hc] at h2
  exact facesState_congr (by ring)
    (by funext t; fin_cases t <;> simp)
    (by
      funext i
      by_cases hi : i = i₀
      · subst hi; simp; ring
      · simp [hi])
    rfl (fun _ _ ht => ht) (fun _ _ ht => ht) (fun _ _ ha => ha) h2

private lemma facesState_attach_d3_C_6 {d s v a00 a01 a10 a11 a20 a21 : ℕ} (hv : 1 ≤ v)
    {F : Fin 2 → ℕ} {bw bc : Fin 3 → ℕ} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState 2 d s 3 3 F bw bc (fun _ _ => True) (fun _ _ => True)
      (fun i j => j.val = i.val ∨ j.val = (i.val + 1) % 3) b_ext c_ext) :
    HasFacesState 2 (d + (a00 + a01 + a10 + a11 + a20 + a21) * v)
      (s + (a00 + a01 + a10 + a11 + a20 + a21) * (v - 1)) 3 3
      ![F 0 + a00 + a10 + a20, F 1 + a01 + a11 + a21]
      ![bw 0 + (a00 + a01) * v, bw 1 + (a10 + a11) * v, bw 2 + (a20 + a21) * v] bc
      (fun _ _ => True) (fun _ _ => True)
      (fun i j => j.val = i.val ∨ j.val = (i.val + 1) % 3) b_ext
      (Multiset.replicate (a00 + a01 + a10 + a11 + a20 + a21) v + c_ext) := by
  have h1 := facesState_attach_d3_C_pair hv 0 (a0 := a00) (a1 := a01) h
  have h2 := facesState_attach_d3_C_pair hv 1 (a0 := a10) (a1 := a11) h1
  have h3 := facesState_attach_d3_C_pair hv 2 (a0 := a20) (a1 := a21) h2
  have hs : s + (a00 + a01) * (v - 1) + (a10 + a11) * (v - 1) + (a20 + a21) * (v - 1) =
      s + (a00 + a01 + a10 + a11 + a20 + a21) * (v - 1) := by ring
  have hc : Multiset.replicate (a20 + a21) v +
      (Multiset.replicate (a10 + a11) v + (Multiset.replicate (a00 + a01) v + c_ext)) =
      Multiset.replicate (a00 + a01 + a10 + a11 + a20 + a21) v + c_ext := by
    apply Multiset.ext.mpr; intro m
    simp only [Multiset.count_add, Multiset.count_replicate]
    split_ifs <;> omega
  rw [hs, hc] at h3
  exact facesState_congr (by ring)
    (by funext t; fin_cases t <;> simp)
    (by funext i; fin_cases i <;> simp)
    rfl (fun _ _ ht => ht) (fun _ _ ht => ht) (fun _ _ ha => ha) h3

private lemma exists_new_idx_of_mem {nb nb' v : ℕ} (hnb : nb ≤ nb')
    {bw0 : Fin nb → ℕ} {bw' : Fin nb' → ℕ} {B_in : Multiset ℕ}
    (hpre : ∀ i : Fin nb, bw' (Fin.castLE hnb i) = bw0 i)
    (heq : (List.ofFn bw' : Multiset ℕ) = (List.ofFn bw0 : Multiset ℕ) + B_in)
    (hv : v ∈ B_in) :
    ∃ i : Fin nb', nb ≤ i.val ∧ bw' i = v := by
  have hsplit : (List.ofFn bw' : Multiset ℕ) =
      (List.ofFn (fun i : Fin nb => bw' (Fin.castLE hnb i)) : Multiset ℕ) +
      (List.ofFn (fun i : Fin (nb' - nb) => bw' ⟨nb + i.val, by omega⟩) : Multiset ℕ) := by
    have hlen : nb + (nb' - nb) = nb' := by omega
    have hL : List.ofFn bw' =
        List.ofFn (fun i : Fin nb => bw' (Fin.castLE hnb i)) ++
        List.ofFn (fun i : Fin (nb' - nb) => bw' ⟨nb + i.val, by omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        rw [List.getElem_ofFn]
        by_cases hk : k < nb
        · rw [List.getElem_append_left (by simp [hk]), List.getElem_ofFn]; rfl
        · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          congr 1; exact Fin.ext (by simp; omega)
    rw [hL, Multiset.coe_add]
  have hfun : (fun i : Fin nb => bw' (Fin.castLE hnb i)) = bw0 := funext hpre
  rw [hfun] at hsplit
  have htail : (List.ofFn (fun i : Fin (nb' - nb) => bw' ⟨nb + i.val, by omega⟩) : Multiset ℕ) = B_in :=
    add_left_cancel (hsplit.symm.trans heq)
  have hmem : v ∈ List.ofFn (fun i : Fin (nb' - nb) => bw' ⟨nb + i.val, by omega⟩) :=
    Multiset.mem_coe.mp (htail ▸ hv)
  rcases List.mem_ofFn.mp hmem with ⟨j, hj⟩
  exact ⟨⟨nb + j.val, by omega⟩, by simp, hj⟩

private lemma h2r1_h1_s1A_P2_aux {d Q S sB rc c1 a0 a1 a2 j0 j1 j2 : ℕ}
    (hdA : 2 + Q + S = d) (hsB1 : 1 ≤ sB) (hc1 : 1 ≤ c1)
    (hrc_eq : rc = S + sB + 3) (hdC : 2 * rc + c1 = d)
    (ha0 : 2 ≤ a0) (ha1 : 2 ≤ a1) (ha2 : 2 ≤ a2) (ha10 : a1 ≤ a0) (ha20 : a2 ≤ a0)
    (hsum_a : a0 + a1 + a2 = sB + c1 + 6) (hjsum : j0 + j1 + j2 = S) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 2 ::ₘ Q ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = (a0 + 2 * j0) ::ₘ (a1 + 2 * j1) ::ₘ (a2 + 2 * j2) ::ₘ Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate rc 2 + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ha03 : 3 ≤ a0 := by omega
  let m1 := 2 * sB + c1 + 2
  have hgrow := facesState_grow_forest_face m1 (1 : Fin 2)
    ![a0 - 2, a1 - 2] (fun _ => 0)
    (a2 ::ₘ Multiset.replicate sB 1)
    (Multiset.replicate (sB + 1) 2 + Multiset.replicate c1 1)
    d2_facesState (fun _ _ => trivial) (fun _ _ => trivial)
    (by simp [m1]; omega)
    (fun x hx => by
      rcases Multiset.mem_cons.mp hx with rfl | hx'
      · omega
      · rw [(Multiset.mem_replicate.mp hx').2]; omega)
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with hy' | hy'
      · rw [(Multiset.mem_replicate.mp hy').2]; omega
      · rw [(Multiset.mem_replicate.mp hy').2]; omega)
    (by simp [Fin.sum_univ_two, m1]; omega)
    (by simp [m1]; omega)
    (fun _ => by simp [Fin.sum_univ_two]; omega)
  rcases hgrow with ⟨nb', nc', hnb', hnc', bw', bc', wTouch', cTouch', adj',
    hbw_pre, _, hbw_ms, hbc_ms, hwt_pre, _, hwt_new, _, _, hst1⟩
  have ha2_in : a2 ∈ a2 ::ₘ Multiset.replicate sB 1 := Multiset.mem_cons_self _ _
  rcases exists_new_idx_of_mem hnb' hbw_pre hbw_ms ha2_in with ⟨i2, hi2_ge, hi2_eq⟩
  have hi2_ne0 : i2 ≠ Fin.castLE hnb' 0 := fun h => by have := congrArg Fin.val h; simp at this; omega
  have hi2_ne1 : i2 ≠ Fin.castLE hnb' 1 := fun h => by have := congrArg Fin.val h; simp at this; omega
  have hst2 := facesState_add_loop2_iter j0 hst1 (Fin.castLE hnb' 0) 1 (hwt_pre 0 1 trivial)
  have hst3 := facesState_add_loop2_iter j1 hst2 (Fin.castLE hnb' 1) 1 (hwt_pre 1 1 trivial)
  have hst4 := facesState_add_loop2_iter j2 hst3 i2 1 (hwt_new i2 hi2_ge)
  rcases facesState_to_realizable (facesState_cast (d' := d) (by clear * - hdA hrc_eq hdC hjsum; omega) hst4) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show 0 + j0 + j1 + j2 = S by omega]
    exact ofFn_two_add _ 2 Q _ (by simp) (by simp [m1]; omega)
  · rw [hfy, add_zero]
    set bw1 := Function.update bw' (Fin.castLE hnb' 0) (bw' (Fin.castLE hnb' 0) + 2 * j0)
    set bw2 := Function.update bw1 (Fin.castLE hnb' 1) (bw1 (Fin.castLE hnb' 1) + 2 * j1)
    set bw3 := Function.update bw2 i2 (bw2 i2 + 2 * j2)
    have hbw'_0 : bw' (Fin.castLE hnb' 0) = a0 := by rw [hbw_pre 0]; simp; omega
    have hbw1_1 : bw1 (Fin.castLE hnb' 1) = a1 := by simp [bw1, Fin.ext_iff, hbw_pre 1]; omega
    have hbw2_2 : bw2 i2 = a2 := by simp [bw2, bw1, hi2_ne1, hi2_ne0, hi2_eq]
    have hup0 : (List.ofFn bw1 : Multiset ℕ) + {a0} = (List.ofFn bw' : Multiset ℕ) + {a0 + 2 * j0} := by
      have h := ofFn_update_add_k bw' (Fin.castLE hnb' 0) (2 * j0)
      change (List.ofFn bw1 : Multiset ℕ) + _ = _ at h
      rw [hbw'_0] at h; exact h
    have hup1 : (List.ofFn bw2 : Multiset ℕ) + {a1} = (List.ofFn bw1 : Multiset ℕ) + {a1 + 2 * j1} := by
      have h := ofFn_update_add_k bw1 (Fin.castLE hnb' 1) (2 * j1)
      change (List.ofFn bw2 : Multiset ℕ) + _ = _ at h
      rw [hbw1_1] at h; exact h
    have hup2 : (List.ofFn bw3 : Multiset ℕ) + {a2} = (List.ofFn bw2 : Multiset ℕ) + {a2 + 2 * j2} := by
      have h := ofFn_update_add_k bw2 i2 (2 * j2)
      change (List.ofFn bw3 : Multiset ℕ) + _ = _ at h
      rw [hbw2_2] at h; exact h
    have hbw'_ms : (List.ofFn bw' : Multiset ℕ) = a0 ::ₘ a1 ::ₘ a2 ::ₘ Multiset.replicate sB 1 := by
      rw [hbw_ms]
      exact ofFn_two_add _ a0 a1 _ (by simp; omega) (by simp; omega)
    have hsum_ms : (List.ofFn bw3 : Multiset ℕ) + {a0} + {a1} + {a2} =
        ((a0 + 2 * j0) ::ₘ (a1 + 2 * j1) ::ₘ (a2 + 2 * j2) ::ₘ Multiset.replicate sB 1) +
          {a0} + {a1} + {a2} := by
      calc (List.ofFn bw3 : Multiset ℕ) + {a0} + {a1} + {a2}
          = ((List.ofFn bw3 : Multiset ℕ) + {a2}) + {a0} + {a1} := by ac_rfl
        _ = ((List.ofFn bw2 : Multiset ℕ) + {a2 + 2 * j2}) + {a0} + {a1} := by rw [hup2]
        _ = ((List.ofFn bw2 : Multiset ℕ) + {a1}) + {a0} + {a2 + 2 * j2} := by ac_rfl
        _ = ((List.ofFn bw1 : Multiset ℕ) + {a1 + 2 * j1}) + {a0} + {a2 + 2 * j2} := by rw [hup1]
        _ = ((List.ofFn bw1 : Multiset ℕ) + {a0}) + {a1 + 2 * j1} + {a2 + 2 * j2} := by ac_rfl
        _ = ((List.ofFn bw' : Multiset ℕ) + {a0 + 2 * j0}) + {a1 + 2 * j1} + {a2 + 2 * j2} := by rw [hup0]
        _ = _ := by rw [hbw'_ms]; simp only [← Multiset.singleton_add]; ac_rfl
    exact add_right_cancel (add_right_cancel (add_right_cancel hsum_ms))
  · rw [hfz, hbc_ms, ofFn_two_add _ 2 2 _ (by simp) (by simp)]
    apply Multiset.ext.mpr; intro m
    simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_replicate, Multiset.count_zero]
    clear * - hrc_eq hjsum; split_ifs <;> omega

private lemma tail_of_grow_pre {n0 n1 : ℕ} (hn : n0 ≤ n1) {f0 : Fin n0 → ℕ} {f1 : Fin n1 → ℕ}
    {M : Multiset ℕ} (hpre : ∀ i : Fin n0, f1 (Fin.castLE hn i) = f0 i)
    (hms : (List.ofFn f1 : Multiset ℕ) = (List.ofFn f0 : Multiset ℕ) + M) :
    (List.ofFn (fun i : Fin (n1 - n0) => f1 ⟨n0 + i.val, by omega⟩) : Multiset ℕ) = M := by
  have hsplit : (List.ofFn f1 : Multiset ℕ) =
      (List.ofFn (fun i : Fin n0 => f1 (Fin.castLE hn i)) : Multiset ℕ) +
      (List.ofFn (fun i : Fin (n1 - n0) => f1 ⟨n0 + i.val, by omega⟩) : Multiset ℕ) := by
    have hL : List.ofFn f1 =
        List.ofFn (fun i : Fin n0 => f1 (Fin.castLE hn i)) ++
        List.ofFn (fun i : Fin (n1 - n0) => f1 ⟨n0 + i.val, by omega⟩) := by
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        rw [List.getElem_ofFn]
        by_cases hk : k < n0
        · rw [List.getElem_append_left (by simp [hk]), List.getElem_ofFn]; rfl
        · rw [List.getElem_append_right (by simp; omega), List.getElem_ofFn]
          congr 1; exact Fin.ext (by simp; omega)
    rw [hL, Multiset.coe_add]
  have hfun : (fun i : Fin n0 => f1 (Fin.castLE hn i)) = f0 := funext hpre
  rw [hfun] at hsplit
  exact add_left_cancel (hsplit.symm.trans hms)

private lemma h2r1_h1_s1A_Pge3 {d P Q S sB rc c1 p' q' t' k0 k1 k2 : ℕ}
    (hP3 : 3 ≤ P) (hPQ : P ≤ Q) (hdA : P + Q + S = d)
    (hp'2 : 2 ≤ p') (hq'2 : 2 ≤ q') (ht'2 : 2 ≤ t') (hc1 : 1 ≤ c1)
    (hrc_eq : rc = S + sB + 3) (hdC : 2 * rc + c1 = d)
    (hsum' : p' + q' + t' = sB + c1 + 6) (hksum : k0 + k1 + k2 = S) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = P ::ₘ Q ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = (p' + 2 * k0) ::ₘ (q' + 2 * k1) ::ₘ (t' + 2 * k2) ::ₘ Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate rc 2 + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨s0, s1, m0, m1, hs01, hm0_eq, hm1_eq, hm01⟩ :
      ∃ s0 s1 m0 m1 : ℕ, s0 + s1 = S ∧ s0 + m0 = P - 3 ∧ s1 + m1 = Q - 3 ∧ m0 + m1 = 2 * sB + c1 :=
    ⟨min S (P - 3), S - min S (P - 3), P - 3 - min S (P - 3), Q - 3 - (S - min S (P - 3)),
      by omega, by omega, by omega, by omega⟩
  obtain ⟨u0, v0, u1, v1, hu01, hv01, h2u0, h2u1⟩ :
      ∃ u0 v0 u1 v1 : ℕ, u0 + u1 = sB ∧ v0 + v1 = c1 ∧ 2 * u0 + v0 = m0 ∧ 2 * u1 + v1 = m1 :=
    ⟨min sB (m0 / 2), m0 - 2 * min sB (m0 / 2), sB - min sB (m0 / 2),
      c1 - (m0 - 2 * min sB (m0 / 2)), by omega, by omega, by omega, by omega⟩
  obtain ⟨a0, a1, a2, ha0, ha1, ha2, ha_sum⟩ :
      ∃ a0 a1 a2 : ℕ, a0 ≤ p' - 2 ∧ a1 ≤ q' - 2 ∧ a2 ≤ t' - 2 ∧ a0 + a1 + a2 = u0 + v0 :=
    ⟨min (p' - 2) (u0 + v0), min (q' - 2) (u0 + v0 - min (p' - 2) (u0 + v0)),
      (u0 + v0) - min (p' - 2) (u0 + v0) - min (q' - 2) (u0 + v0 - min (p' - 2) (u0 + v0)),
      by omega, by omega, by omega, by omega⟩
  obtain ⟨k0a, k0b, k1a, k1b, k2a, k2b, hk0e, hk1e, hk2e, hka_s, hkb_s⟩ :
      ∃ k0a k0b k1a k1b k2a k2b : ℕ,
        k0a + k0b = k0 ∧ k1a + k1b = k1 ∧ k2a + k2b = k2 ∧
        k0a + k1a + k2a = s0 ∧ k0b + k1b + k2b = s1 :=
    ⟨min k0 s0, k0 - min k0 s0, min k1 (s0 - min k0 s0), k1 - min k1 (s0 - min k0 s0),
      s0 - min k0 s0 - min k1 (s0 - min k0 s0), k2 - (s0 - min k0 s0 - min k1 (s0 - min k0 s0)),
      by omega, by omega, by omega, by omega, by omega⟩
  have hgrow0 := facesState_grow_forest_face m0 (0 : Fin 2)
    ![a0, a1, a2] (fun _ => 0)
    (Multiset.replicate u0 1) (Multiset.replicate u0 2 + Multiset.replicate v0 1)
    d3_facesState (fun _ _ => trivial) (fun _ _ => trivial)
    (by simp; omega)
    (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega)
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with hy' | hy'
      · rw [(Multiset.mem_replicate.mp hy').2]; omega
      · rw [(Multiset.mem_replicate.mp hy').2]; omega)
    (by simp [Fin.sum_univ_three]; omega)
    (by simp; omega)
    (fun hm => by simp [Fin.sum_univ_three]; omega)
  rcases hgrow0 with ⟨nb1, nc1, hnb1, hnc1, bw1, bc1, wTouch1, cTouch1, adj1,
    hbw1_pre, hbc1_pre, hbw1_ms, hbc1_ms, hwt1_pre, _, _, _, _, hst1⟩
  have hst1t := facesState_trim hnb1 hnc1 hst1
  have hgrow1 := facesState_grow_forest_face m1 (1 : Fin 2)
    ![(p' - 2) - a0, (q' - 2) - a1, (t' - 2) - a2] (fun _ => 0)
    (Multiset.replicate u1 1) (Multiset.replicate u1 2 + Multiset.replicate v1 1)
    hst1t (fun i _ => hwt1_pre i 1 trivial) (fun _ _ => False.elim (by omega))
    (by simp; omega)
    (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega)
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with hy' | hy'
      · rw [(Multiset.mem_replicate.mp hy').2]; omega
      · rw [(Multiset.mem_replicate.mp hy').2]; omega)
    (by simp [Fin.sum_univ_three]; omega)
    (by simp; omega)
    (fun hm => by simp [Fin.sum_univ_three]; omega)
  rcases hgrow1 with ⟨nb2, nc2, hnb2, hnc2, bw2, bc2, wTouch2, cTouch2, adj2,
    hbw2_pre, hbc2_pre, hbw2_ms, hbc2_ms, hwt2_pre, _, _, _, _, hst2⟩
  have h3 := facesState_add_loop2_iter k0a hst2 (Fin.castLE hnb2 0) 0 (hwt2_pre 0 0 (hwt1_pre 0 0 trivial))
  have h4 := facesState_add_loop2_iter k0b h3 (Fin.castLE hnb2 0) 1 (hwt2_pre 0 1 (hwt1_pre 0 1 trivial))
  have h5 := facesState_add_loop2_iter k1a h4 (Fin.castLE hnb2 1) 0 (hwt2_pre 1 0 (hwt1_pre 1 0 trivial))
  have h6 := facesState_add_loop2_iter k1b h5 (Fin.castLE hnb2 1) 1 (hwt2_pre 1 1 (hwt1_pre 1 1 trivial))
  have h7 := facesState_add_loop2_iter k2a h6 (Fin.castLE hnb2 2) 0 (hwt2_pre 2 0 (hwt1_pre 2 0 trivial))
  have h8 := facesState_add_loop2_iter k2b h7 (Fin.castLE hnb2 2) 1 (hwt2_pre 2 1 (hwt1_pre 2 1 trivial))
  rcases facesState_to_realizable (facesState_cast (d' := d) (by clear * - hdA hP3 hPQ hs01 hm0_eq hm1_eq hm01 hrc_eq hdC hka_s hkb_s; omega) h8) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  have htrim_b := tail_of_grow_pre hnb1 hbw1_pre hbw1_ms
  have htrim_c := tail_of_grow_pre hnc1 hbc1_pre hbc1_ms
  have hbw2_vals : bw2 (Fin.castLE hnb2 0) = p' ∧ bw2 (Fin.castLE hnb2 1) = q' ∧ bw2 (Fin.castLE hnb2 2) = t' := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hbw2_pre 0, hbw1_pre 0]; simp; omega
    · rw [hbw2_pre 1, hbw1_pre 1]; simp; omega
    · rw [hbw2_pre 2, hbw1_pre 2]; simp; omega
  have hbw2_ms' : (List.ofFn bw2 : Multiset ℕ) = p' ::ₘ q' ::ₘ t' ::ₘ Multiset.replicate u1 1 := by
    rw [hbw2_ms]
    exact ofFn_three_add _ p' q' t' _
      (by simp [hbw1_pre 0]; omega) (by simp [hbw1_pre 1]; omega) (by simp [hbw1_pre 2]; omega)
  have hbc2_ms' : (List.ofFn bc2 : Multiset ℕ) =
      Multiset.replicate 3 2 + (Multiset.replicate u1 2 + Multiset.replicate v1 1) := by
    rw [hbc2_ms, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp [hbc1_pre 0, hbc1_pre 1, hbc1_pre 2]; rfl
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show 0 + k0a + k0b + k1a + k1b + k2a + k2b = S by clear * - hs01 hka_s hkb_s; omega]
    exact ofFn_two_add _ P Q _
      (by simp; clear * - hP3 hm0_eq hka_s; omega)
      (by simp; clear * - hP3 hPQ hm1_eq hkb_s; omega)
  · rw [hfy, htrim_b, add_zero]
    set g0 := bw2
    set g1 := Function.update g0 (Fin.castLE hnb2 0) (g0 (Fin.castLE hnb2 0) + 2 * k0a)
    set g2 := Function.update g1 (Fin.castLE hnb2 0) (g1 (Fin.castLE hnb2 0) + 2 * k0b)
    set g3 := Function.update g2 (Fin.castLE hnb2 1) (g2 (Fin.castLE hnb2 1) + 2 * k1a)
    set g4 := Function.update g3 (Fin.castLE hnb2 1) (g3 (Fin.castLE hnb2 1) + 2 * k1b)
    set g5 := Function.update g4 (Fin.castLE hnb2 2) (g4 (Fin.castLE hnb2 2) + 2 * k2a)
    set g6 := Function.update g5 (Fin.castLE hnb2 2) (g5 (Fin.castLE hnb2 2) + 2 * k2b)
    have hg0_0 : g0 (Fin.castLE hnb2 0) = p' := hbw2_vals.1
    have hg1_0 : g1 (Fin.castLE hnb2 0) = p' + 2 * k0a := by simp [g1, hg0_0]
    have hg2_1 : g2 (Fin.castLE hnb2 1) = q' := by simp [g2, g1, Fin.ext_iff, hbw2_vals.2.1]
    have hg3_1 : g3 (Fin.castLE hnb2 1) = q' + 2 * k1a := by simp [g3, hg2_1]
    have hg4_2 : g4 (Fin.castLE hnb2 2) = t' := by simp [g4, g3, g2, g1, Fin.ext_iff, hbw2_vals.2.2]
    have hg5_2 : g5 (Fin.castLE hnb2 2) = t' + 2 * k2a := by simp [g5, hg4_2]
    have hup1 : (List.ofFn g1 : Multiset ℕ) + {p'} = (List.ofFn g0 : Multiset ℕ) + {p' + 2 * k0a} := by
      have h := ofFn_update_add_k g0 (Fin.castLE hnb2 0) (2 * k0a)
      change (List.ofFn g1 : Multiset ℕ) + _ = _ at h; rw [hg0_0] at h; exact h
    have hup2 : (List.ofFn g2 : Multiset ℕ) + {p' + 2 * k0a} = (List.ofFn g1 : Multiset ℕ) + {p' + 2 * k0} := by
      have h := ofFn_update_add_k g1 (Fin.castLE hnb2 0) (2 * k0b)
      change (List.ofFn g2 : Multiset ℕ) + _ = _ at h
      rw [hg1_0, show p' + 2 * k0a + 2 * k0b = p' + 2 * k0 by clear * - hk0e; omega] at h; exact h
    have hup3 : (List.ofFn g3 : Multiset ℕ) + {q'} = (List.ofFn g2 : Multiset ℕ) + {q' + 2 * k1a} := by
      have h := ofFn_update_add_k g2 (Fin.castLE hnb2 1) (2 * k1a)
      change (List.ofFn g3 : Multiset ℕ) + _ = _ at h; rw [hg2_1] at h; exact h
    have hup4 : (List.ofFn g4 : Multiset ℕ) + {q' + 2 * k1a} = (List.ofFn g3 : Multiset ℕ) + {q' + 2 * k1} := by
      have h := ofFn_update_add_k g3 (Fin.castLE hnb2 1) (2 * k1b)
      change (List.ofFn g4 : Multiset ℕ) + _ = _ at h
      rw [hg3_1, show q' + 2 * k1a + 2 * k1b = q' + 2 * k1 by clear * - hk1e; omega] at h; exact h
    have hup5 : (List.ofFn g5 : Multiset ℕ) + {t'} = (List.ofFn g4 : Multiset ℕ) + {t' + 2 * k2a} := by
      have h := ofFn_update_add_k g4 (Fin.castLE hnb2 2) (2 * k2a)
      change (List.ofFn g5 : Multiset ℕ) + _ = _ at h; rw [hg4_2] at h; exact h
    have hup6 : (List.ofFn g6 : Multiset ℕ) + {t' + 2 * k2a} = (List.ofFn g5 : Multiset ℕ) + {t' + 2 * k2} := by
      have h := ofFn_update_add_k g5 (Fin.castLE hnb2 2) (2 * k2b)
      change (List.ofFn g6 : Multiset ℕ) + _ = _ at h
      rw [hg5_2, show t' + 2 * k2a + 2 * k2b = t' + 2 * k2 by clear * - hk2e; omega] at h; exact h
    have h12 : (List.ofFn g2 : Multiset ℕ) + {p'} = (List.ofFn g0 : Multiset ℕ) + {p' + 2 * k0} := by
      have h : (List.ofFn g2 : Multiset ℕ) + {p'} + {p' + 2 * k0a} =
          (List.ofFn g0 : Multiset ℕ) + {p' + 2 * k0} + {p' + 2 * k0a} := by
        calc (List.ofFn g2 : Multiset ℕ) + {p'} + {p' + 2 * k0a}
            = ((List.ofFn g2 : Multiset ℕ) + {p' + 2 * k0a}) + {p'} := by ac_rfl
          _ = ((List.ofFn g1 : Multiset ℕ) + {p'}) + {p' + 2 * k0} := by rw [hup2]; ac_rfl
          _ = _ := by rw [hup1]; ac_rfl
      exact add_right_cancel h
    have h34 : (List.ofFn g4 : Multiset ℕ) + {q'} = (List.ofFn g2 : Multiset ℕ) + {q' + 2 * k1} := by
      have h : (List.ofFn g4 : Multiset ℕ) + {q'} + {q' + 2 * k1a} =
          (List.ofFn g2 : Multiset ℕ) + {q' + 2 * k1} + {q' + 2 * k1a} := by
        calc (List.ofFn g4 : Multiset ℕ) + {q'} + {q' + 2 * k1a}
            = ((List.ofFn g4 : Multiset ℕ) + {q' + 2 * k1a}) + {q'} := by ac_rfl
          _ = ((List.ofFn g3 : Multiset ℕ) + {q'}) + {q' + 2 * k1} := by rw [hup4]; ac_rfl
          _ = _ := by rw [hup3]; ac_rfl
      exact add_right_cancel h
    have h56 : (List.ofFn g6 : Multiset ℕ) + {t'} = (List.ofFn g4 : Multiset ℕ) + {t' + 2 * k2} := by
      have h : (List.ofFn g6 : Multiset ℕ) + {t'} + {t' + 2 * k2a} =
          (List.ofFn g4 : Multiset ℕ) + {t' + 2 * k2} + {t' + 2 * k2a} := by
        calc (List.ofFn g6 : Multiset ℕ) + {t'} + {t' + 2 * k2a}
            = ((List.ofFn g6 : Multiset ℕ) + {t' + 2 * k2a}) + {t'} := by ac_rfl
          _ = ((List.ofFn g5 : Multiset ℕ) + {t'}) + {t' + 2 * k2} := by rw [hup6]; ac_rfl
          _ = _ := by rw [hup5]; ac_rfl
      exact add_right_cancel h
    have htot : (List.ofFn g6 : Multiset ℕ) + Multiset.replicate u0 1 + {p'} + {q'} + {t'} =
        ((p' + 2 * k0) ::ₘ (q' + 2 * k1) ::ₘ (t' + 2 * k2) ::ₘ Multiset.replicate sB 1) +
          {p'} + {q'} + {t'} := by
      have hrep : Multiset.replicate u1 1 + Multiset.replicate u0 1 = Multiset.replicate sB 1 := by
        rw [← Multiset.replicate_add, show u1 + u0 = sB by clear * - hu01; omega]
      calc (List.ofFn g6 : Multiset ℕ) + Multiset.replicate u0 1 + {p'} + {q'} + {t'}
          = ((List.ofFn g6 : Multiset ℕ) + {t'}) + Multiset.replicate u0 1 + {p'} + {q'} := by ac_rfl
        _ = ((List.ofFn g4 : Multiset ℕ) + {q'}) + Multiset.replicate u0 1 + {p'} + {t' + 2 * k2} := by rw [h56]; ac_rfl
        _ = ((List.ofFn g2 : Multiset ℕ) + {p'}) + Multiset.replicate u0 1 + {q' + 2 * k1} + {t' + 2 * k2} := by rw [h34]; ac_rfl
        _ = (List.ofFn g0 : Multiset ℕ) + Multiset.replicate u0 1 + {p' + 2 * k0} + {q' + 2 * k1} + {t' + 2 * k2} := by rw [h12]; ac_rfl
        _ = _ := by
          change (List.ofFn bw2 : Multiset ℕ) + _ + _ + _ + _ = _
          rw [hbw2_ms']; simp only [← Multiset.singleton_add]
          calc {p'} + ({q'} + ({t'} + Multiset.replicate u1 1)) + Multiset.replicate u0 1 +
                {p' + 2 * k0} + {q' + 2 * k1} + {t' + 2 * k2}
              = {p' + 2 * k0} + ({q' + 2 * k1} + ({t' + 2 * k2} +
                (Multiset.replicate u1 1 + Multiset.replicate u0 1))) + {p'} + {q'} + {t'} := by ac_rfl
            _ = _ := by rw [hrep]
    exact add_right_cancel (add_right_cancel (add_right_cancel htot))
  · rw [hfz, hbc2_ms', htrim_c, add_zero]
    apply Multiset.ext.mpr; intro m
    simp only [Multiset.count_add, Multiset.count_replicate]
    clear * - hrc_eq hu01 hv01 hka_s hkb_s hs01; split_ifs <;> omega

private lemma h2r1_h1_s1A {d P Q S p q t sB rc c1 : ℕ}
    (hP2 : 2 ≤ P) (hPQ : P ≤ Q) (_hS2 : 2 ≤ S) (hdA : P + Q + S = d)
    (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (ht2 : 2 ≤ t) (hsB1 : 1 ≤ sB)
    (hdB : p + q + t + sB = d) (hc1 : 1 ≤ c1) (hdC : 2 * rc + c1 = d)
    (heuler : (sB + 3) + (rc + c1) = P + Q) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = P ::ₘ Q ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate sB 1 ∧
      fullCycleType z = Multiset.replicate rc 2 + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hrc_eq : rc = S + sB + 3 := by omega
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hksum⟩ :
      ∃ k0 k1 k2 : ℕ, 2 * k0 ≤ p - 2 ∧ 2 * k1 ≤ q - 2 ∧ 2 * k2 ≤ t - 2 ∧ k0 + k1 + k2 = S := by
    have hpeel : S ≤ (p - 2) / 2 + (q - 2) / 2 + (t - 2) / 2 := by omega
    exact ⟨min S ((p - 2) / 2), min (S - min S ((p - 2) / 2)) ((q - 2) / 2),
      S - min S ((p - 2) / 2) - min (S - min S ((p - 2) / 2)) ((q - 2) / 2),
      by omega, by omega, by omega, by omega⟩
  obtain ⟨p', q', t', hp_e, hq_e, ht_e, hp'2, hq'2, ht'2, hsum'⟩ :
      ∃ p' q' t' : ℕ, p' + 2 * k0 = p ∧ q' + 2 * k1 = q ∧ t' + 2 * k2 = t ∧
        2 ≤ p' ∧ 2 ≤ q' ∧ 2 ≤ t' ∧ p' + q' + t' = sB + c1 + 6 :=
    ⟨p - 2 * k0, q - 2 * k1, t - 2 * k2, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  by_cases hP_eq2 : P = 2
  · subst hP_eq2
    by_cases h1 : q' ≤ p' ∧ t' ≤ p'
    · rcases h2r1_h1_s1A_P2_aux hdA hsB1 hc1 hrc_eq hdC hp'2 hq'2 ht'2 h1.1 h1.2 hsum' hksum with
        ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
      exact ⟨x, y, z, hx, by rw [hy, hp_e, hq_e, ht_e], hz, hxyz, htr⟩
    · by_cases h2 : p' ≤ q' ∧ t' ≤ q'
      · rcases h2r1_h1_s1A_P2_aux (j0 := k1) (j1 := k0) (j2 := k2) hdA hsB1 hc1 hrc_eq hdC
            hq'2 hp'2 ht'2 h2.1 h2.2 (by omega) (by omega) with
          ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
        exact ⟨x, y, z, hx, by rw [hy, Multiset.cons_swap, hp_e, hq_e, ht_e], hz, hxyz, htr⟩
      · rcases h2r1_h1_s1A_P2_aux (j0 := k2) (j1 := k0) (j2 := k1) hdA hsB1 hc1 hrc_eq hdC
            ht'2 hp'2 hq'2 (by omega) (by omega) (by omega) (by omega) with
          ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
        refine ⟨x, y, z, hx, ?_, hz, hxyz, htr⟩
        rw [hy, hp_e, hq_e, ht_e, Multiset.cons_swap t p, Multiset.cons_swap t q]
  · rcases h2r1_h1_s1A_Pge3 (by omega) hPQ hdA hp'2 hq'2 ht'2 hc1 hrc_eq hdC hsum' hksum with
      ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
    exact ⟨x, y, z, hx, by rw [hy, hp_e, hq_e, ht_e], hz, hxyz, htr⟩

private lemma h2r1_h1_s1B_P2 {d Q S w v : ℕ} {B C : Multiset ℕ}
    (hQ6 : 6 ≤ Q) (_hS2 : 2 ≤ S) (hd : 2 + Q + S = d)
    (hB : Branch d B) (hC : Branch d C)
    (hBC : B.card + C.card = 2 + Q) (hB4 : 4 ≤ B.card) (hC4 : 4 ≤ C.card)
    (h1B : 1 ∈ B) (h1C : 1 ∈ C)
    (hw_mem : w ∈ B) (hw3 : 3 ≤ w) (hv_mem : v ∈ C) (hv3 : 3 ≤ v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 2 ::ₘ Q ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  -- Helper: when `w ≠ v + 1`, place `1 ∈ C` onto `W_0` in face `0` of `D_1`!
  have hmain : ∀ {w' v' : ℕ} {B' C' : Multiset ℕ},
      Branch d B' → Branch d C' → B'.card + C'.card = 2 + Q → 4 ≤ B'.card → 4 ≤ C'.card →
      1 ∈ B' → 1 ∈ C' → w' ∈ B' → 3 ≤ w' → v' ∈ C' → 3 ≤ v' → w' ≠ v' + 1 →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = 2 ::ₘ Q ::ₘ Multiset.replicate S 1 ∧
        fullCycleType y = B' ∧ fullCycleType z = C' ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro w' v' B' C' hB' hC' hBC' hB4' hC4' h1B' h1C' hw' hw3' hv' hv3' hne
    have h1C_er : 1 ∈ C'.erase v' := (Multiset.mem_erase_of_ne (by omega)).mpr h1C'
    have h1B_er : 1 ∈ B'.erase w' := (Multiset.mem_erase_of_ne (by omega)).mpr h1B'
    set b_rem := B'.erase w'
    set c_rem := (C'.erase v').erase 1
    have hB_dec : B' = w' ::ₘ b_rem := (Multiset.cons_erase hw').symm
    have hC_dec : C' = v' ::ₘ 1 ::ₘ c_rem := by
      rw [Multiset.cons_erase h1C_er, Multiset.cons_erase hv']
    have hb_card : b_rem.card = B'.card - 1 := by
      rw [Multiset.card_erase_of_mem hw']; simp only [Nat.pred_eq_sub_one]
    have hc_card : c_rem.card = C'.card - 2 := by
      rw [Multiset.card_erase_of_mem h1C_er, Multiset.card_erase_of_mem hv']
      simp only [Nat.pred_eq_sub_one]; omega
    have hb_sum : b_rem.sum + w' = d := by
      have := congrArg Multiset.sum hB_dec; rw [hB'.2.1, Multiset.sum_cons] at this; omega
    have hc_sum : c_rem.sum + v' + 1 = d := by
      have := congrArg Multiset.sum hC_dec; rw [hC'.2.1, Multiset.sum_cons, Multiset.sum_cons] at this; omega
    have hb_pos : ∀ x ∈ b_rem, 0 < x := fun x hx => hB'.1 x (Multiset.mem_of_mem_erase hx)
    have hc_pos : ∀ y ∈ c_rem, 0 < y := fun y hy =>
      hC'.1 y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy))
    have hd1 := subState_to_facesState subState_D1
    have hst1 := facesState_add_c1 hd1 0 0 trivial
    let eb0 := w' - 3
    let ec0 := v' - 2
    have hne_e : eb0 ≠ ec0 := by clear * - hne hw3' hv3'; omega
    by_cases hS_le : S ≤ eb0 ∧ S ≤ ec0
    · have hst2 := facesState_add_digons S hst1 0 0 trivial
      have hgrow := facesState_grow_forest_face (Q - 1) (1 : Fin 2)
        ![eb0 - S] ![ec0 - S] b_rem c_rem hst2
        (fun _ _ => trivial) (fun _ _ => trivial)
        (by clear * - hBC' hb_card hc_card hB4' hC4' hQ6; omega) hb_pos hc_pos
        (by simp; clear * - hd hQ6 hb_sum hS_le hw3'; omega)
        (by simp; clear * - hd hQ6 hc_sum hS_le hv3'; omega)
        (fun _ => by simp; clear * - hne_e hS_le; omega)
      rcases hgrow with ⟨_, _, _, _, _, _, _, _, _, _, _, hbw_ms, hbc_ms, _, _, _, _, _, hst3⟩
      rcases facesState_to_realizable (facesState_cast (d' := d) (by clear * - hd hQ6; omega) hst3) with
        ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
      refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
      · rw [hfx, zero_add]
        exact ofFn_two_add _ 2 Q _ (by simp) (by simp; clear * - hQ6; omega)
      · rw [hfy, hbw_ms, add_zero, hB_dec]
        exact ofFn_one_add _ w' _ (by simp [eb0]; clear * - hw3' hS_le; omega)
      · rw [hfz, hbc_ms, add_zero, hC_dec]
        rw [ofFn_one_add _ v' _ (by simp [ec0]; clear * - hv3' hS_le; omega)]
        rw [add_comm, Multiset.singleton_add, Multiset.cons_swap]
    · by_cases hlt : eb0 < ec0
      · have heb_ltS : eb0 < S := by clear * - hS_le hlt; omega
        have hst2 := facesState_add_digons eb0 hst1 0 0 trivial
        let d2 := d - w'
        let er := ec0 - eb0
        have her1 : 1 ≤ er := by clear * - hlt; omega
        have hgcd : (b_rem + (er ::ₘ c_rem)).gcd = 1 :=
          Nat.eq_one_of_dvd_one (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl h1B_er)))
        have hmt : HasMultiTree d2 b_rem (er ::ₘ c_rem) :=
          universal_multiTree (b_rem.card + (er ::ₘ c_rem).card) rfl
            (multiset_ne_zero_of_mem h1B_er) Multiset.cons_ne_zero
            hb_pos
            (fun y hy => (Multiset.mem_cons.mp hy).elim (fun h => by clear * - h her1; omega) (hc_pos y))
            (by clear * - hb_sum; omega) (by simp only [Multiset.sum_cons]; clear * - hc_sum hw3' hv3' hlt; omega)
            (by rw [hgcd, one_mul, Multiset.card_cons]; clear * - hd hQ6 hBC' hb_card hc_card hB4' hC4' hb_sum hw3' heb_ltS; omega)
        have hst3 := facesState_glue_multiTree_C (k₂ := Q - 1)
          (by rw [Multiset.card_cons]; clear * - hBC' hb_card hc_card hB4' hC4' hQ6; omega) hst2 0 1 trivial hmt
        rcases facesState_to_realizable (facesState_cast (d' := d) (by clear * - hw3' hb_sum; omega) hst3) with
          ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
        · rw [hfx]
          have hs_eq : 0 + eb0 + (d2 - (Q - 1)) = S := by clear * - hd hQ6 hw3' hb_sum heb_ltS; omega
          rw [hs_eq]
          exact ofFn_two_add _ 2 Q _ (by simp) (by simp; clear * - hQ6; omega)
        · rw [hfy, zero_add, hB_dec]
          exact ofFn_one_add _ w' _ (by simp [eb0]; clear * - hw3'; omega)
        · rw [hfz, hC_dec]
          rw [ofFn_one_add _ v' _ (by simp [er, eb0, ec0]; clear * - hv3' hlt; omega)]
          simp only [add_zero, Multiset.singleton_add]
      · have hec_ltS : ec0 < S := by clear * - hS_le hlt hne_e; omega
        have hst2 := facesState_add_digons ec0 hst1 0 0 trivial
        let d2 := d - v' - 1
        let er := eb0 - ec0
        have her1 : 1 ≤ er := by clear * - hlt hne_e; omega
        have hgcd : ((er ::ₘ b_rem) + c_rem).gcd = 1 :=
          Nat.eq_one_of_dvd_one (Multiset.gcd_dvd (Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem h1B_er))))
        have hmt : HasMultiTree d2 (er ::ₘ b_rem) c_rem :=
          universal_multiTree ((er ::ₘ b_rem).card + c_rem.card) rfl
            Multiset.cons_ne_zero (Multiset.card_pos.mp (by clear * - hc_card hC4'; omega))
            (fun x hx => (Multiset.mem_cons.mp hx).elim (fun h => by clear * - h her1; omega) (hb_pos x))
            hc_pos
            (by simp only [Multiset.sum_cons]; clear * - hb_sum hw3' hv3' hlt hne_e; omega)
            (by clear * - hc_sum; omega)
            (by rw [hgcd, one_mul, Multiset.card_cons]; clear * - hd hQ6 hBC' hb_card hc_card hB4' hC4' hc_sum hv3' hec_ltS; omega)
        have hst3 := facesState_glue_multiTree_W (k₂ := Q - 1)
          (by rw [Multiset.card_cons]; clear * - hBC' hb_card hc_card hB4' hC4' hQ6; omega) hst2 0 1 trivial hmt
        rcases facesState_to_realizable (facesState_cast (d' := d) (by clear * - hv3' hc_sum; omega) hst3) with
          ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
        · rw [hfx]
          have hs_eq : 0 + ec0 + (d2 - (Q - 1)) = S := by clear * - hd hQ6 hv3' hc_sum hec_ltS; omega
          rw [hs_eq]
          exact ofFn_two_add _ 2 Q _ (by simp) (by simp; clear * - hQ6; omega)
        · rw [hfy, zero_add, hB_dec]
          exact ofFn_one_add _ w' _ (by simp [er, eb0, ec0]; clear * - hw3' hlt hne_e; omega)
        · rw [hfz, hC_dec]
          rw [ofFn_one_add _ v' _ (by simp [ec0]; clear * - hv3'; omega)]
          simp only [add_zero, Multiset.singleton_add]
  by_cases hne : w ≠ v + 1
  · exact hmain hB hC hBC hB4 hC4 h1B h1C hw_mem hw3 hv_mem hv3 hne
  · exact realizable_swap_bc (hmain hC hB (by clear * - hBC; omega) hC4 hB4 h1C h1B hv_mem hv3 hw_mem hw3
      (by clear * - hne; omega))

private lemma h2r1_h1_s1B_w3v3 {P Q : ℕ}
    (hP3 : 3 ≤ P) (hPQ : P ≤ Q) (hsum : P + Q = 8) :
    ∃ x y z : Perm (Fin 10),
      fullCycleType x = P ::ₘ Q ::ₘ Multiset.replicate 2 1 ∧
      fullCycleType y = 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType z = 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 := facesState_add_digons 1 d3_facesState 0 0 (by decide)
  have h2 := facesState_add_digons 1 h1 1 1 (by decide)
  have hPQ_cases : (P = 3 ∧ Q = 5) ∨ (P = 4 ∧ Q = 4) := by omega
  rcases hPQ_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h3 := facesState_add_c1 h2 2 1 trivial
    have h4 := facesState_add_b1 h3 2 1 trivial
    rcases facesState_to_realizable (facesState_cast (d' := 10) rfl h4) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx]; exact ofFn_two_add _ 3 5 _ (by decide) (by decide)
    · rw [hfy, add_zero]; exact ofFn_three_add _ 3 3 3 _ (by decide) (by decide) (by decide)
    · rw [hfz, add_zero]; exact ofFn_three_add _ 3 3 3 _ (by decide) (by decide) (by decide)
  · have h3 := facesState_add_c1 h2 2 0 trivial
    have h4 := facesState_add_b1 h3 2 1 trivial
    rcases facesState_to_realizable (facesState_cast (d' := 10) rfl h4) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx]; exact ofFn_two_add _ 4 4 _ (by decide) (by decide)
    · rw [hfy, add_zero]; exact ofFn_three_add _ 3 3 3 _ (by decide) (by decide) (by decide)
    · rw [hfz, add_zero]; exact ofFn_three_add _ 3 3 3 _ (by decide) (by decide) (by decide)

private lemma h2r1_h1_s1B_PQ4_c2eq1 {d S p q t c0 c1 : ℕ}
    (hS2 : 2 ≤ S) (hd : 8 + S = d)
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hsumB : p + q + t = 7 + S)
    (hc1_2 : 2 ≤ c1) (hc10 : c1 ≤ c0) (hc0_3 : 3 ≤ c0) (hsumC : c0 + c1 = 6 + S) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 4 ::ₘ 4 ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = t ::ₘ q ::ₘ p ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType z = c0 ::ₘ c1 ::ₘ Multiset.replicate 2 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hspec : S = 2 ∧ p = 3 ∧ q = 3 ∧ t = 3 ∧ c0 = 4 ∧ c1 = 4
  · rcases hspec with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have h1 := facesState_add_c1 d2_facesState 0 0 trivial
    have h2 := facesState_add_digons 1 h1 1 0 trivial
    have h3 := facesState_add_white_leaf h2 1 1 trivial
    have h4 := facesState_add_digons 1 h3 (Fin.last 2) 1 rfl
    have h5 := facesState_add_c1 h4 (Fin.last 2) 1 rfl
    have h6 := facesState_add_b1 h5 0 0 trivial
    rcases facesState_to_realizable (facesState_cast (d' := d) (by omega) h6) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
    · rw [hfx]; exact ofFn_two_add _ 4 4 _ (by decide) (by decide)
    · rw [hfy, add_zero]; exact ofFn_three_add _ 3 3 3 _ (by decide) (by decide) (by decide)
    · rw [hfz, ofFn_two_add _ 4 4 _ (by decide) (by decide)]; decide
  · have hc0_ge : p + 2 ≤ c0 := by omega
    by_cases ht4 : 4 ≤ t
    · have h1 := facesState_attach_digon_W (x := p) (by omega) d2_facesState 0 1 trivial
      have h2 := facesState_add_c1 h1 0 0 trivial
      have h3 := facesState_add_c1 h2 0 1 trivial
      by_cases hc1_3 : 3 ≤ c1
      · have h4 := facesState_add_b1 h3 1 0 trivial
        have h5 := facesState_d2_digons (k := S - (p - 1))
          (eb₀ := t - 4) (eb₁ := q - 2) (ec₀ := c0 - p - 2) (ec₁ := c1 - 3)
          (by omega) (by omega) h4
        rcases facesState_to_realizable (facesState_cast (d' := d) (by omega) h5) with
          ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
        · rw [hfx, show 0 + (p - 1) + (S - (p - 1)) = S by omega]
          exact ofFn_two_add _ 4 4 _ (by decide) (by decide)
        · rw [hfy, ofFn_two_add _ t q _ (by simp; omega) (by simp; omega)]
          simp only [add_zero, Multiset.replicate_one]; rw [add_comm ({1} : Multiset ℕ) {p}, Multiset.singleton_add]
        · rw [hfz, ofFn_two_add _ c0 c1 _ (by simp; omega) (by simp; omega)]
          exact congrArg (c0 ::ₘ c1 ::ₘ ·) (by decide)
      · have hc1_eq : c1 = 2 := by omega
        have h4 := facesState_add_b1 h3 0 0 trivial
        have h5 := facesState_d2_digons (k := S - (p - 1))
          (eb₀ := t - 4) (eb₁ := q - 2) (ec₀ := c0 - p - 3) (ec₁ := 0)
          (by omega) (by omega) h4
        rcases facesState_to_realizable (facesState_cast (d' := d) (by omega) h5) with
          ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
        · rw [hfx, show 0 + (p - 1) + (S - (p - 1)) = S by omega]
          exact ofFn_two_add _ 4 4 _ (by decide) (by decide)
        · rw [hfy, ofFn_two_add _ t q _ (by simp; omega) (by simp; omega)]
          simp only [add_zero, Multiset.replicate_one]; rw [add_comm ({1} : Multiset ℕ) {p}, Multiset.singleton_add]
        · rw [hfz, ofFn_two_add _ c0 c1 _ (by simp; omega) (by simp; omega)]
          exact congrArg (c0 ::ₘ c1 ::ₘ ·) (by decide)
    · have hS_eq : S = 2 := by omega
      have hp_eq : p = 3 := by omega
      have hq_eq : q = 3 := by omega
      have ht_eq : t = 3 := by omega
      have h1 := facesState_attach_digon_W (x := 3) (by omega) d2_facesState 0 1 trivial
      have h2 := facesState_add_c1 h1 0 0 trivial
      have h3 := facesState_add_c1 h2 1 1 trivial
      by_cases hc1_3 : c1 = 3
      · have hc0_5 : c0 = 5 := by omega
        have h4 := facesState_add_b1 h3 1 0 trivial
        rcases facesState_to_realizable (facesState_cast (d' := d) (by omega) h4) with
          ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        subst hS_eq hp_eq hq_eq ht_eq hc1_3 hc0_5
        refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
        · rw [hfx]; exact ofFn_two_add _ 4 4 _ (by decide) (by decide)
        · rw [hfy, ofFn_two_add _ 3 3 _ (by decide) (by decide)]; decide
        · rw [hfz, ofFn_two_add _ 5 3 _ (by decide) (by decide)]; decide
      · have hc1_2 : c1 = 2 := by omega
        have hc0_6 : c0 = 6 := by omega
        have h4 := facesState_add_b1 h3 0 0 trivial
        rcases facesState_to_realizable (facesState_cast (d' := d) (by omega) h4) with
          ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
        subst hS_eq hp_eq hq_eq ht_eq hc1_2 hc0_6
        refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
        · rw [hfx]; exact ofFn_two_add _ 4 4 _ (by decide) (by decide)
        · rw [hfy, ofFn_two_add _ 3 3 _ (by decide) (by decide)]; decide
        · rw [hfz, ofFn_two_add _ 6 2 _ (by decide) (by decide)]; decide

private lemma h2r1_h1_s1B_PQ4_D3 {d S p q t c0 c1 c2 w0 w1 w2 z0 z1 z2 : ℕ} {iw iz : Fin 3}
    (hd : 8 + S = d) (hsumB : p + q + t = 7 + S) (hsumC : c0 + c1 + c2 = 7 + S)
    (hmsW : (w0 ::ₘ w1 ::ₘ {w2} : Multiset ℕ) = t ::ₘ q ::ₘ {p})
    (hmsZ : (z0 ::ₘ z1 ::ₘ {z2} : Multiset ℕ) = c0 ::ₘ c1 ::ₘ {c2})
    (hw0 : (if iw = 0 then 3 else 2) ≤ w0) (hw1 : (if iw = 1 then 3 else 2) ≤ w1)
    (hw2 : (if iw = 2 then 3 else 2) ≤ w2)
    (hz0 : (if iz = 0 then 3 else 2) ≤ z0) (hz1 : (if iz = 1 then 3 else 2) ≤ z1)
    (hz2 : (if iz = 2 then 3 else 2) ≤ z2)
    (h02 : (w0 - if iw = 0 then 3 else 2) + (z2 - if iz = 2 then 3 else 2) ≤ S)
    (h10 : (w1 - if iw = 1 then 3 else 2) + (z0 - if iz = 0 then 3 else 2) ≤ S)
    (h21 : (w2 - if iw = 2 then 3 else 2) + (z1 - if iz = 1 then 3 else 2) ≤ S) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 4 ::ₘ 4 ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = t ::ₘ q ::ₘ p ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType z = c0 ::ₘ c1 ::ₘ c2 ::ₘ Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hwsum : w0 + w1 + w2 = 7 + S := by
    have := congrArg Multiset.sum hmsW
    simp only [Multiset.sum_cons, Multiset.sum_singleton] at this
    clear * - this hsumB; omega
  have hzsum : z0 + z1 + z2 = 7 + S := by
    have := congrArg Multiset.sum hmsZ
    simp only [Multiset.sum_cons, Multiset.sum_singleton] at this
    clear * - this hsumC; omega
  have h1 := facesState_add_c1 d3_facesState iw 0 trivial
  have h2 := facesState_add_b1 h1 iz 1 trivial
  have h3 := facesState_d3_digons (k := S)
    (eb₀ := w0 - if iw = 0 then 3 else 2) (eb₁ := w1 - if iw = 1 then 3 else 2)
    (eb₂ := w2 - if iw = 2 then 3 else 2)
    (ec₀ := z0 - if iz = 0 then 3 else 2) (ec₁ := z1 - if iz = 1 then 3 else 2)
    (ec₂ := z2 - if iz = 2 then 3 else 2)
    (by clear * - hw0 hw1 hw2 hwsum; fin_cases iw <;> simp at hw0 hw1 hw2 ⊢ <;> omega)
    (by clear * - hz0 hz1 hz2 hzsum; fin_cases iz <;> simp at hz0 hz1 hz2 ⊢ <;> omega)
    h02 h10 h21 h2
  rcases facesState_to_realizable (facesState_cast (d' := d) (by clear * - hd; omega) h3) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, zero_add]
    exact ofFn_two_add _ 4 4 _ (by decide) (by decide)
  · rw [hfy, add_zero]
    rw [ofFn_three_add _ w0 w1 w2 _
      (by clear * - hw0; fin_cases iw <;> simp at hw0 ⊢ <;> omega)
      (by clear * - hw1; fin_cases iw <;> simp at hw1 ⊢ <;> omega)
      (by clear * - hw2; fin_cases iw <;> simp at hw2 ⊢ <;> omega)]
    have hms := congrArg (· + ({1} : Multiset ℕ)) hmsW
    simpa only [Multiset.cons_add, Multiset.singleton_add, Multiset.replicate_one,
      Multiset.cons_swap] using hms
  · rw [hfz, add_zero]
    rw [ofFn_three_add _ z0 z1 z2 _
      (by clear * - hz0; fin_cases iz <;> simp at hz0 ⊢ <;> omega)
      (by clear * - hz1; fin_cases iz <;> simp at hz1 ⊢ <;> omega)
      (by clear * - hz2; fin_cases iz <;> simp at hz2 ⊢ <;> omega)]
    have hms := congrArg (· + ({1} : Multiset ℕ)) hmsZ
    simpa only [Multiset.cons_add, Multiset.singleton_add, Multiset.replicate_one,
      Multiset.cons_swap] using hms

private lemma h2r1_h1_s1B_PQ4_D2_bigW {d S p q t c0 c1 c2 : ℕ}
    (hd : 8 + S = d) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hsumB : p + q + t = 7 + S)
    (hc2_2 : 2 ≤ c2) (hc0_3 : 3 ≤ c0) (hsumC : c0 + c1 + c2 = 7 + S)
    (ht_ge : c2 + 2 ≤ t) (hc1_ge : p + 2 ≤ c1) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 4 ::ₘ 4 ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = t ::ₘ q ::ₘ p ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType z = c0 ::ₘ c1 ::ₘ c2 ::ₘ Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 := facesState_attach_digon_C (y := c2) (by omega) d2_facesState 0 0 trivial
  have h2 := facesState_add_b1 h1 0 0 trivial
  have h3 := facesState_attach_digon_W (x := p) (by omega) h2 1 1 trivial
  have h4 := facesState_add_c1 h3 1 1 trivial
  have h5 := facesState_d2_digons (k := S - (c2 - 1) - (p - 1))
    (eb₀ := t - c2 - 2) (eb₁ := q - 3) (ec₀ := c0 - 3) (ec₁ := c1 - p - 2)
    (by omega) (by omega) h4
  rcases facesState_to_realizable (facesState_cast (d' := d) (by omega) h5) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show 0 + (c2 - 1) + (p - 1) + (S - (c2 - 1) - (p - 1)) = S by omega]
    exact ofFn_two_add _ 4 4 _ (by decide) (by decide)
  · rw [hfy, ofFn_two_add _ t q _ (by simp; omega) (by simp; omega)]
    simp only [add_zero, Multiset.singleton_add, Multiset.replicate_one]
  · rw [hfz, ofFn_two_add _ c0 c1 _ (by simp; omega) (by simp; omega)]
    simp only [add_zero, Multiset.replicate_one]; rw [add_comm ({1} : Multiset ℕ) {c2}, Multiset.singleton_add]

private lemma h2r1_h1_s1B_PQ4_D2_bigC {d S p q t c0 c1 c2 : ℕ}
    (hd : 8 + S = d) (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (hsumB : p + q + t = 7 + S)
    (hc2_2 : 2 ≤ c2) (hc1_2 : 2 ≤ c1) (hsumC : c0 + c1 + c2 = 7 + S)
    (hc0_ge : p + 3 ≤ c0) (ht_ge : c2 + 2 ≤ t) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 4 ::ₘ 4 ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = t ::ₘ q ::ₘ p ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType z = c0 ::ₘ c1 ::ₘ c2 ::ₘ Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1 := facesState_attach_digon_W (x := p) (by omega) d2_facesState 0 1 trivial
  have h2 := facesState_add_b1 h1 0 1 trivial
  have h3 := facesState_attach_digon_C (y := c2) (by omega) h2 0 0 trivial
  have h4 := facesState_add_c1 h3 1 0 trivial
  have h5 := facesState_d2_digons (k := S - (p - 1) - (c2 - 1))
    (eb₀ := t - c2 - 2) (eb₁ := q - 3) (ec₀ := c0 - p - 3) (ec₁ := c1 - 2)
    (by omega) (by omega) h4
  rcases facesState_to_realizable (facesState_cast (d' := d) (by omega) h5) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, show 0 + (p - 1) + (c2 - 1) + (S - (p - 1) - (c2 - 1)) = S by omega]
    exact ofFn_two_add _ 4 4 _ (by decide) (by decide)
  · rw [hfy, ofFn_two_add _ t q _ (by simp; omega) (by simp; omega)]
    simp only [add_zero, Multiset.replicate_one]; rw [add_comm ({1} : Multiset ℕ) {p}, Multiset.singleton_add]
  · rw [hfz, ofFn_two_add _ c0 c1 _ (by simp; omega) (by simp; omega)]
    simp only [add_zero, Multiset.replicate_one]; rw [add_comm ({1} : Multiset ℕ) {c2}, Multiset.singleton_add]

private lemma h2r1_h1_s1B_PQ4 {d S p q t c0 c1 c2 : ℕ}
    (hS2 : 2 ≤ S) (hd : 8 + S = d)
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hsumB : p + q + t = 7 + S)
    (hc2_1 : 1 ≤ c2) (hc21 : c2 ≤ c1) (hc1_2 : 2 ≤ c1) (hc10 : c1 ≤ c0) (hc0_3 : 3 ≤ c0)
    (hsumC : c0 + c1 + c2 = 7 + S) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 4 ::ₘ 4 ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = t ::ₘ q ::ₘ p ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType z = c0 ::ₘ c1 ::ₘ c2 ::ₘ Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hc2_eq1 : c2 = 1
  · subst hc2_eq1
    rcases h2r1_h1_s1B_PQ4_c2eq1 hS2 hd hp2 hpq hq3 hqt hsumB hc1_2 hc10 hc0_3 (by omega) with
      ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
    refine ⟨x, y, z, hfx, hfy, ?_, hxyz, htr⟩
    rw [hfz]; apply Multiset.ext.mpr; intro m
    simp only [Multiset.count_cons, Multiset.count_replicate]; split_ifs <;> omega
  · have hc2_2 : 2 ≤ c2 := by omega
    obtain ⟨w0, w1, w2, iw, eb_hi, eb_lo, hmsW, hw0, hw1, hw2, hwhi, hwlo, hwmid,
        hB_hi_le, hB_lo3, hB_hi_cases, hB_lo_le, hB_eq_lo⟩ :
        ∃ (w0 w1 w2 : ℕ) (iw : Fin 3) (eb_hi eb_lo : ℕ),
          (w0 ::ₘ w1 ::ₘ {w2} : Multiset ℕ) = t ::ₘ q ::ₘ {p} ∧
          (if iw = 0 then 3 else 2) ≤ w0 ∧ (if iw = 1 then 3 else 2) ≤ w1 ∧
          (if iw = 2 then 3 else 2) ≤ w2 ∧
          (w0 - if iw = 0 then 3 else 2) = eb_hi ∧ (w2 - if iw = 2 then 3 else 2) = eb_lo ∧
          2 * (w1 - if iw = 1 then 3 else 2) ≤ S ∧
          eb_hi ≤ S ∧ 3 * eb_lo ≤ S ∧ (eb_hi = t - 3 ∨ 2 * eb_hi ≤ S + 1) ∧
          eb_lo ≤ p - 2 ∧ (p = t → eb_lo = t - 3) := by
      by_cases h1 : q < t
      · exact ⟨t, q, p, 0, t - 3, p - 2, rfl, by simp; omega, by simp; omega, by simp; omega,
          by simp, by simp, by simp; omega, by omega, by omega, Or.inl rfl, le_rfl, fun h => by omega⟩
      · by_cases h2 : p < q
        · exact ⟨q, t, p, 1, q - 2, p - 2, by rw [Multiset.cons_swap],
            by simp; omega, by simp; omega, by simp; omega, by simp, by simp, by simp; omega,
            by omega, by omega, Or.inr (by omega), le_rfl, fun h => by omega⟩
        · exact ⟨q, p, t, 2, q - 2, t - 3, by rw [show p = t by omega, show q = t by omega],
            by simp; omega, by simp; omega, by simp; omega, by simp, by simp, by simp; omega,
            by omega, by omega, Or.inr (by omega), by omega, fun _ => rfl⟩
    obtain ⟨z0, z1, z2, iz, ec_hi, ec_lo, hmsZ, hz0, hz1, hz2, hzhi, hzlo, hzmid,
        hC_hi_le, hC_lo3, hC_hi_cases, hC_lo_le⟩ :
        ∃ (z0 z1 z2 : ℕ) (iz : Fin 3) (ec_hi ec_lo : ℕ),
          (z0 ::ₘ z1 ::ₘ {z2} : Multiset ℕ) = c0 ::ₘ c1 ::ₘ {c2} ∧
          (if iz = 0 then 3 else 2) ≤ z0 ∧ (if iz = 1 then 3 else 2) ≤ z1 ∧
          (if iz = 2 then 3 else 2) ≤ z2 ∧
          (z1 - if iz = 1 then 3 else 2) = ec_hi ∧ (z2 - if iz = 2 then 3 else 2) = ec_lo ∧
          2 * (z0 - if iz = 0 then 3 else 2) ≤ S ∧
          ec_hi ≤ S ∧ 3 * ec_lo ≤ S ∧ (ec_hi = c0 - 3 ∨ 2 * ec_hi ≤ S + 1) ∧
          ec_lo ≤ c2 - 2 := by
      by_cases h1 : c1 < c0
      · exact ⟨c1, c0, c2, 1, c0 - 3, c2 - 2, by rw [Multiset.cons_swap],
          by simp; omega, by simp; omega, by simp; omega, by simp, by simp, by simp; omega,
          by omega, by omega, Or.inl rfl, le_rfl⟩
      · by_cases h2 : c2 < c1
        · exact ⟨c0, c1, c2, 0, c1 - 2, c2 - 2, rfl,
            by simp; omega, by simp; omega, by simp; omega, by simp, by simp, by simp; omega,
            by omega, by omega, Or.inr (by omega), le_rfl⟩
        · exact ⟨c2, c1, c0, 2, c1 - 2, c0 - 3, by rw [show c2 = c0 by omega, show c1 = c0 by omega],
            by simp; omega, by simp; omega, by simp; omega, by simp, by simp, by simp; omega,
            by omega, by omega, Or.inr (by omega), by omega⟩
    by_cases hhall : eb_hi + ec_lo ≤ S ∧ ec_hi + eb_lo ≤ S
    · exact h2r1_h1_s1B_PQ4_D3 (iw := iw) (iz := iz) hd hsumB hsumC hmsW hmsZ hw0 hw1 hw2 hz0 hz1 hz2
        (by clear * - hwhi hzlo hhall; omega)
        (by clear * - hwmid hzmid; omega)
        (by clear * - hwlo hzhi hhall; omega)
    · by_cases hbigW : S < eb_hi + ec_lo
      · have hB_eq : eb_hi = t - 3 := by
          rcases hB_hi_cases with h | h
          · exact h
          · exfalso; clear * - hbigW hB_hi_le hC_lo3 h; omega
        exact h2r1_h1_s1B_PQ4_D2_bigW hd hp2 hq3 hsumB hc2_2 hc0_3 hsumC
          (by clear * - hbigW hB_eq hC_lo_le hB_hi_le hC_lo3 hp2 hq3 hqt hsumB hc21 hc10 hsumC; omega)
          (by clear * - hbigW hB_eq hC_lo_le hp2 hq3 hqt hsumB hc21; omega)
      · have hbigC : S < ec_hi + eb_lo := by clear * - hhall hbigW; omega
        have hC_eq : ec_hi = c0 - 3 := by
          rcases hC_hi_cases with h | h
          · exact h
          · exfalso; clear * - hbigC hC_hi_le hB_lo3 h; omega
        have ht_ge : c2 + 2 ≤ t := by
          by_cases hpt : p = t
          · have := hB_eq_lo hpt
            clear * - hbigC hC_eq this hpt hpq hqt hsumB hc2_2 hc21 hc10 hsumC; omega
          · clear * - hbigC hC_eq hB_lo_le hpt hpq hqt hc2_2 hc21 hc10 hsumC; omega
        exact h2r1_h1_s1B_PQ4_D2_bigC hd hp2 hq3 hsumB hc2_2 hc1_2 hsumC
          (by clear * - hbigC hC_eq hB_lo_le hC_hi_le hB_lo3 hp2 hpq hqt hsumB hc2_2 hc21 hc10 hsumC; omega)
          ht_ge

private lemma h2r1_h1_s1B_alleq_v3mod1 {d P Q S w rc : ℕ}
    (hP3 : 3 ≤ P) (_hQ5 : 5 ≤ Q) (hPQ : P ≤ Q) (hd : P + Q + S = d)
    (hrc3 : 3 ≤ rc) (hmod : rc % 3 = 1)
    (hBsum : 3 * w + 1 = d) (hCsum : rc * 3 + 1 = d) (hPQ_rc : P + Q = rc + 5) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = P ::ₘ Q ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = w ::ₘ w ::ₘ w ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate rc 3 + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hw_eq : w = rc := by clear * - hBsum hCsum; omega
  obtain ⟨k, hk1, hrc_eq⟩ : ∃ k, 1 ≤ k ∧ rc = 3 * k + 1 :=
    ⟨(rc - 1) / 3, by clear * - hrc3 hmod; omega, by clear * - hrc3 hmod; omega⟩
  let t1c : Fin 2 := if 4 ≤ P then 0 else 1
  obtain ⟨m0', hm0'_def, hm0'_le⟩ : ∃ m0', m0' = (if 4 ≤ P then P - 4 else 0) ∧ m0' ≤ 3 * (k - 1) := by
    refine ⟨if 4 ≤ P then P - 4 else 0, rfl, ?_⟩
    clear * - hP3 hPQ hPQ_rc hrc_eq hk1; split_ifs <;> omega
  obtain ⟨a0_f0, a0_f1, a1_f0, a1_f1, a2_f0, a2_f1, ha0, ha1, ha2, hf0, hf1⟩ :
      ∃ a0_f0 a0_f1 a1_f0 a1_f1 a2_f0 a2_f1 : ℕ,
        a0_f0 + a0_f1 = k - 1 ∧ a1_f0 + a1_f1 = k - 1 ∧ a2_f0 + a2_f1 = k - 1 ∧
        a0_f0 + a1_f0 + a2_f0 = m0' ∧ a0_f1 + a1_f1 + a2_f1 = 3 * (k - 1) - m0' := by
    refine ⟨min (k - 1) m0', (k - 1) - min (k - 1) m0',
      min (k - 1) (m0' - min (k - 1) m0'), (k - 1) - min (k - 1) (m0' - min (k - 1) m0'),
      m0' - min (k - 1) m0' - min (k - 1) (m0' - min (k - 1) m0'),
      (k - 1) - (m0' - min (k - 1) m0' - min (k - 1) (m0' - min (k - 1) m0')),
      ?_, ?_, ?_, ?_, ?_⟩ <;> (clear * - hm0'_le; omega)
  have h5 := facesState_add_c1 d3_attach_pair31 1 t1c trivial
  have h5_flat := facesState_congr (d' := 10)
    (F' := ![3 + (if 4 ≤ P then 1 else 0), 5 + (if 4 ≤ P then 0 else 1)])
    (bw' := ![4, 3, 2]) (bc' := ![2, 2, 2])
    rfl
    (by funext t; dsimp only [t1c]; fin_cases t <;> (by_cases h4 : 4 ≤ P <;> simp [h4]))
    (by funext i; fin_cases i <;> rfl)
    rfl (fun _ _ ht => ht) (fun _ _ ht => ht) (fun _ _ ha => ha) h5
  have h6 := facesState_attach_d3_C_6 (v := 3) (by decide)
    (a00 := a0_f0) (a01 := a0_f1) (a10 := a1_f0) (a11 := a1_f1) (a20 := a2_f0) (a21 := a2_f1) h5_flat
  have h7 := facesState_d3_digons (k := 3)
    (eb₀ := 0) (eb₁ := 1) (eb₂ := 2) (ec₀ := 1) (ec₁ := 1) (ec₂ := 1)
    rfl rfl (by decide) (by decide) (by decide) h6
  rcases facesState_to_realizable (facesState_cast (d' := d)
      (by clear * - hCsum hrc_eq hk1 ha0 ha1 ha2; omega) h7) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hs_eq : 1 + (a0_f0 + a0_f1 + a1_f0 + a1_f1 + a2_f0 + a2_f1) * (3 - 1) + 3 = S := by
      clear * - hd hCsum hPQ_rc hrc_eq hk1 ha0 ha1 ha2; omega
    rw [hs_eq]
    exact ofFn_two_add _ P Q _
      (by by_cases h4 : 4 ≤ P <;> (simp only [h4, ↓reduceIte] at hm0'_def ⊢; simp; clear * - hP3 h4 hm0'_def hf0; omega))
      (by by_cases h4 : 4 ≤ P <;> (simp only [h4, ↓reduceIte] at hm0'_def ⊢; simp; clear * - hP3 h4 hPQ_rc hrc_eq hk1 hm0'_def hm0'_le hf1; omega))
  · rw [hfy]
    exact ofFn_three_add _ w w w _
      (by simp; clear * - hw_eq hrc_eq hk1 ha0; omega)
      (by simp; clear * - hw_eq hrc_eq hk1 ha1; omega)
      (by simp; clear * - hw_eq hrc_eq hk1 ha2; omega)
  · rw [hfz, ofFn_three_add _ 3 3 3 _ (by decide) (by decide) (by decide)]
    apply Multiset.ext.mpr; intro m
    simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate]
    clear * - hrc_eq hk1 ha0 ha1 ha2; split_ifs <;> omega

private lemma h2r1_h1_s1B_alleq_gen {d P Q S w v rc : ℕ}
    (hP3 : 3 ≤ P) (hQ5 : 5 ≤ Q) (_hPQ : P ≤ Q) (hd : P + Q + S = d)
    (hv3 : 3 ≤ v) (hrc3 : 3 ≤ rc)
    (hBsum : 3 * w + 1 = d) (hCsum : rc * v + 1 = d) (hPQ_rc : P + Q = rc + 5)
    (hnot_spec : ¬ (v = 3 ∧ rc % 3 = 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = P ::ₘ Q ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = w ::ₘ w ::ₘ w ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate rc v + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h3w : 3 * w = rc * v := by clear * - hBsum hCsum; omega
  obtain ⟨a0, a1, a2, ha_sum, ha0_hi, ha0_lo3, ha0_hi2, ha1_le, ha1_lo4, ha1_lo3, ha2_hi, ha2_lo⟩ :
      ∃ a0 a1 a2 : ℕ,
        a0 + a1 + a2 = rc - 3 ∧
        3 * a0 + 1 ≤ rc ∧ rc ≤ 3 * a0 + 3 ∧ (rc % 3 ≠ 1 → 3 * a0 + 2 ≤ rc) ∧
        a1 ≤ a0 ∧ rc ≤ 3 * a1 + 4 ∧ (rc % 3 ≠ 1 → rc ≤ 3 * a1 + 3) ∧
        3 * a2 + 3 ≤ rc ∧ rc ≤ 3 * a2 + 5 :=
    ⟨(rc - 1) / 3, (rc - 2) / 3, (rc - 3) / 3,
      by clear * - hrc3; omega, by clear * - hrc3; omega, by clear * - hrc3; omega,
      fun h => by clear * - hrc3 h; omega, by clear * - hrc3; omega,
      by clear * - hrc3; omega, fun h => by clear * - hrc3 h; omega,
      by clear * - hrc3; omega, by clear * - hrc3; omega⟩
  have hv6_of_mod1 : rc % 3 = 1 → 6 ≤ v := by
    intro hmod
    have hdiv : 3 ∣ rc * v := ⟨w, by clear * - h3w; omega⟩
    have hcop : Nat.Coprime 3 rc :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
        (fun ⟨k, hk⟩ => by clear * - hk hmod; omega)
    rcases hcop.dvd_of_dvd_mul_left hdiv with ⟨m, rfl⟩
    clear * - hv3 hnot_spec hmod; omega
  have ha0v : a0 * v + 2 ≤ w := by
    by_cases hmod : rc % 3 = 1
    · have hv6 := hv6_of_mod1 hmod; nlinarith only [ha0_hi, hv6, h3w]
    · have h2 := ha0_hi2 hmod; nlinarith only [h2, hv3, h3w]
  have ha1v : a1 * v + 2 ≤ w := by nlinarith only [ha1_le, ha0v, hv3]
  have ha2v : a2 * v + 3 ≤ w := by nlinarith only [ha2_hi, hv3, h3w]
  let t1b : Fin 2 := if 4 ≤ P then 0 else 1
  let t1c : Fin 2 := if 5 ≤ P then 0 else 1
  obtain ⟨m0', hm0'_def, hm0'_le⟩ :
      ∃ m0', m0' = P - 3 - (if 4 ≤ P then 1 else 0) - (if 5 ≤ P then 1 else 0) ∧ m0' ≤ rc - 3 := by
    refine ⟨P - 3 - (if 4 ≤ P then 1 else 0) - (if 5 ≤ P then 1 else 0), rfl, ?_⟩
    clear * - hP3 hQ5 hPQ_rc hrc3; split_ifs <;> omega
  obtain ⟨a0_f0, a0_f1, a1_f0, a1_f1, a2_f0, a2_f1, ha0f, ha1f, ha2f, hmf0, hmf1⟩ :
      ∃ a0_f0 a0_f1 a1_f0 a1_f1 a2_f0 a2_f1 : ℕ,
        a0_f0 + a0_f1 = a0 ∧ a1_f0 + a1_f1 = a1 ∧ a2_f0 + a2_f1 = a2 ∧
        a0_f0 + a1_f0 + a2_f0 = m0' ∧ a0_f1 + a1_f1 + a2_f1 = (rc - 3) - m0' := by
    refine ⟨min a0 m0', a0 - min a0 m0',
      min a1 (m0' - min a0 m0'), a1 - min a1 (m0' - min a0 m0'),
      m0' - min a0 m0' - min a1 (m0' - min a0 m0'),
      a2 - (m0' - min a0 m0' - min a1 (m0' - min a0 m0')),
      ?_, ?_, ?_, ?_, ?_⟩ <;> (clear * - ha_sum hm0'_le; omega)
  have h1' := facesState_add_b1 d3_facesState 1 t1b trivial
  have h2' := facesState_add_c1 h1' 2 t1c trivial
  have h2_flat := facesState_congr (d' := 8)
    (F' := ![3 + (if 4 ≤ P then 1 else 0) + (if 5 ≤ P then 1 else 0),
             3 + (if 4 ≤ P then 0 else 1) + (if 5 ≤ P then 0 else 1)])
    (bw' := ![2, 2, 3]) (bc' := ![2, 3, 2])
    rfl
    (by funext t; dsimp only [t1b, t1c]; fin_cases t <;> (by_cases h4 : 4 ≤ P <;> by_cases h5 : 5 ≤ P <;> simp [h4, h5]))
    (by funext i; fin_cases i <;> rfl)
    (by funext j; fin_cases j <;> rfl)
    (fun _ _ ht => ht) (fun _ _ ht => ht) (fun _ _ ha => ha) h2'
  have h3' := facesState_attach_d3_C_6 (v := v) (by clear * - hv3; omega)
    (a00 := a0_f0) (a01 := a0_f1) (a10 := a1_f0) (a11 := a1_f1) (a20 := a2_f0) (a21 := a2_f1) h2_flat
  have hsum_av : a0 * v + a1 * v + a2 * v + 3 * v = 3 * w := by
    have hrc_eq : (rc - 3) + 3 = rc := Nat.sub_add_cancel hrc3
    nlinarith only [ha_sum, hrc_eq, h3w]
  have h02' : w + 3 ≤ a0 * v + 2 * v := by nlinarith only [ha0_lo3, hv3, h3w]
  have h02_le : (w - a0 * v - 2) + (v - 2) ≤ 3 * v - 7 := by clear * - h02' ha0v hv3; omega
  have h10' : w + 3 ≤ a1 * v + 2 * v := by
    by_cases hmod : rc % 3 = 1
    · have hv6 := hv6_of_mod1 hmod; nlinarith only [ha1_lo4, hv6, h3w]
    · have h3 := ha1_lo3 hmod; nlinarith only [h3, hv3, h3w]
  have h10_le : (w - a1 * v - 2) + (v - 2) ≤ 3 * v - 7 := by clear * - h10' ha1v hv3; omega
  have h21' : w + 1 ≤ a2 * v + 2 * v := by nlinarith only [ha2_lo, hv3, h3w]
  have h21_le : (w - a2 * v - 3) + (v - 3) ≤ 3 * v - 7 := by clear * - h21' ha2v hv3; omega
  have h4' := facesState_d3_digons (k := 3 * v - 7)
    (eb₀ := w - a0 * v - 2) (eb₁ := w - a1 * v - 2) (eb₂ := w - a2 * v - 3)
    (ec₀ := v - 2) (ec₁ := v - 3) (ec₂ := v - 2)
    (by clear * - hsum_av ha0v ha1v ha2v hv3; omega)
    (by clear * - hv3; omega) h02_le h10_le h21_le h3'
  have htot_sum : a0_f0 + a0_f1 + a1_f0 + a1_f1 + a2_f0 + a2_f1 = rc - 3 := by
    clear * - ha0f ha1f ha2f ha_sum; omega
  have htot_v : (a0_f0 + a0_f1 + a1_f0 + a1_f1 + a2_f0 + a2_f1) * v + 3 * v = rc * v := by
    have hrc_eq : (rc - 3) + 3 = rc := Nat.sub_add_cancel hrc3
    nlinarith only [htot_sum, hrc_eq]
  rcases facesState_to_realizable (facesState_cast (d' := d)
      (by clear * - htot_v hCsum hv3; omega) h4') with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hs_eq : 0 + (a0_f0 + a0_f1 + a1_f0 + a1_f1 + a2_f0 + a2_f1) * (v - 1) + (3 * v - 7) = S := by
      have hv1 : (v - 1) + 1 = v := by clear * - hv3; omega
      have hmul : (a0_f0 + a0_f1 + a1_f0 + a1_f1 + a2_f0 + a2_f1) * (v - 1) + (rc - 3) + 3 * v = rc * v := by
        nlinarith only [htot_sum, htot_v, hv1]
      clear * - hmul hCsum hd hPQ_rc hrc3 hv3; omega
    rw [hs_eq]
    exact ofFn_two_add _ P Q _
      (by by_cases h4 : 4 ≤ P <;> by_cases h5 : 5 ≤ P <;>
            (simp only [h4, h5, ↓reduceIte] at hm0'_def ⊢; simp; clear * - hP3 h4 h5 hm0'_def hmf0; omega))
      (by by_cases h4 : 4 ≤ P <;> by_cases h5 : 5 ≤ P <;>
            (simp only [h4, h5, ↓reduceIte] at hm0'_def ⊢; simp; clear * - hP3 h4 h5 hPQ_rc hrc3 hm0'_def hm0'_le hmf1; omega))
  · rw [hfy, add_zero]
    exact ofFn_three_add _ w w w _
      (by simp [ha0f]; clear * - ha0v; omega)
      (by simp [ha1f]; clear * - ha1v; omega)
      (by simp [ha2f]; clear * - ha2v; omega)
  · rw [hfz, ofFn_three_add _ v v v _
      (by simp; clear * - hv3; omega)
      (by simp; clear * - hv3; omega)
      (by simp; clear * - hv3; omega)]
    apply Multiset.ext.mpr; intro m
    simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate,
      Multiset.count_zero]
    clear * - htot_sum hrc3 hv3; split_ifs <;> omega

private lemma h2r1_h1_s1B_alleq {d P Q S w v rc : ℕ}
    (hP3 : 3 ≤ P) (hQ5 : 5 ≤ Q) (hPQ : P ≤ Q) (_hS2 : 2 ≤ S) (hd : P + Q + S = d)
    (_hw3 : 3 ≤ w) (hv3 : 3 ≤ v) (_hwv7 : 7 ≤ w + v) (hrc3 : 3 ≤ rc)
    (hBsum : 3 * w + 1 = d) (hCsum : rc * v + 1 = d) (hPQ_rc : P + Q = rc + 5) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = P ::ₘ Q ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = w ::ₘ w ::ₘ w ::ₘ Multiset.replicate 1 1 ∧
      fullCycleType z = Multiset.replicate rc v + Multiset.replicate 1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  by_cases hspec : v = 3 ∧ rc % 3 = 1
  · rcases hspec with ⟨rfl, hmod⟩
    exact h2r1_h1_s1B_alleq_v3mod1 hP3 hQ5 hPQ hd hrc3 hmod hBsum hCsum hPQ_rc
  · exact h2r1_h1_s1B_alleq_gen hP3 hQ5 hPQ hd hv3 hrc3 hBsum hCsum hPQ_rc hspec

private lemma h2r1_h1_stratum1_PQ4 {d S p q t sB v : ℕ} {B C : Multiset ℕ}
    (hS2 : 2 ≤ S) (hAsum : 4 + 4 + S = d) (_hB : Branch d B) (hC : Branch d C)
    (hB4 : B.card = 4) (hC4 : C.card = 4)
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hB_eq : B = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate sB 1) (hBsum : p + q + t + sB = d)
    (hBcard : B.card = sB + 3) (hCr2 : 2 ≤ (C.filter (2 ≤ ·)).card)
    (h1C : 1 ∈ C) (hv_mem : v ∈ C) (hv3 : 3 ≤ v) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = 4 ::ₘ 4 ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hsB_eq1 : sB = 1 := by omega
  set C' := C.erase 1
  have hC'_card : C'.card = 3 := by
    rw [Multiset.card_erase_of_mem h1C]; simp only [Nat.pred_eq_sub_one]; omega
  set Lc := C'.sort (· ≤ ·)
  have hLc_coe : (Lc : Multiset ℕ) = C' := C'.sort_eq (· ≤ ·)
  have hLc_len : Lc.length = 3 := by rw [← Multiset.coe_card, hLc_coe, hC'_card]
  have hLc_sort : Lc.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  rcases List.length_eq_three.mp hLc_len with ⟨c2, c1, c0, hLc_eq⟩
  rw [hLc_eq] at hLc_sort hLc_coe
  have hc21 : c2 ≤ c1 := (List.pairwise_cons.mp hLc_sort).1 c1 (by simp)
  have hc10 : c1 ≤ c0 := (List.pairwise_cons.mp (List.pairwise_cons.mp hLc_sort).2).1 c0 (by simp)
  have hC_dec : C = c0 ::ₘ c1 ::ₘ c2 ::ₘ Multiset.replicate 1 1 := by
    have h1 : C = 1 ::ₘ C' := (Multiset.cons_erase h1C).symm
    have h2 : C' = c2 ::ₘ c1 ::ₘ {c0} := by rw [← hLc_coe]; rfl
    rw [h1, h2]; apply Multiset.ext.mpr; intro m
    simp only [Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate]
    split_ifs <;> omega
  have hc2_1 : 1 ≤ c2 := hC.1 c2 (by rw [hC_dec]; simp)
  have hc0_3 : 3 ≤ c0 := by
    have hmem : v ∈ C := hv_mem
    rw [hC_dec] at hmem
    rcases Multiset.mem_cons.mp hmem with rfl | h1'
    · omega
    · rcases Multiset.mem_cons.mp h1' with rfl | h2'
      · omega
      · rcases Multiset.mem_cons.mp h2' with rfl | h3'
        · omega
        · rw [(Multiset.mem_replicate.mp h3').2] at hv3; omega
  have hc1_2 : 2 ≤ c1 := by
    by_contra hc1lt
    have hfilt : (C.filter (2 ≤ ·)).card ≤ 1 := by
      rw [hC_dec]
      simp only [Multiset.replicate_one, Multiset.filter_cons, Multiset.filter_singleton]
      split_ifs <;> simp <;> omega
    omega
  have hsumC : c0 + c1 + c2 = 7 + S := by
    have := congrArg Multiset.sum hC_dec; simp [hC.2.1] at this; omega
  have hB_dec : B = t ::ₘ q ::ₘ p ::ₘ Multiset.replicate 1 1 := by
    rw [hB_eq, hsB_eq1]; apply Multiset.ext.mpr; intro m
    simp only [Multiset.count_cons, Multiset.count_replicate]; omega
  rw [hB_dec, hC_dec]
  exact h2r1_h1_s1B_PQ4 hS2 (by omega) hp2 hpq hq3 hqt (by omega) hc2_1 hc21 hc1_2 hc10 hc0_3 hsumC

private lemma h2r1_h1_stratum1_tv6 {d P Q S p q t sB v : ℕ} {B C : Multiset ℕ}
    (hd10 : 10 ≤ d) (hP3 : 3 ≤ P) (hPQ : P ≤ Q) (hS2 : 2 ≤ S) (hAsum : P + Q + S = d)
    (hC : Branch d C) (hC4 : 4 ≤ C.card) (hB6 : B.card + 6 ≤ d) (hBC_card : B.card + C.card = P + Q)
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t)
    (hB_eq : B = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate sB 1) (hBsum : p + q + t + sB = d)
    (hBcard : B.card = sB + 3) (h1C : 1 ∈ C) (hv3 : 3 ≤ v)
    (hv_max : ∀ y ∈ C, y ≤ v) (htv6 : t + v ≤ 6) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = P ::ₘ Q ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have ht3 : t = 3 := by omega
  have hv3' : v = 3 := by omega
  have hq3' : q = 3 := by omega
  have hp3 : p = 3 := by omega
  have hS_eq : S = 2 := by omega
  have hCcard4 : C.card = 4 := by omega
  set C' := C.erase 1
  have hC'c : C'.card = 3 := by
    rw [Multiset.card_erase_of_mem h1C]; simp only [Nat.pred_eq_sub_one]; omega
  have hC'_le3 : ∀ y ∈ C', y ≤ 3 := fun y hy => hv3' ▸ hv_max y (Multiset.mem_of_mem_erase hy)
  have hC'_sum_le : C'.sum ≤ 9 := by
    have hle := Multiset.sum_le_card_nsmul C' 3 hC'_le3
    simp only [smul_eq_mul, hC'c] at hle; omega
  have hC_sum_eq : 1 + C'.sum = d := by
    have := congrArg Multiset.sum (Multiset.cons_erase h1C)
    rw [hC.2.1, Multiset.sum_cons] at this; omega
  have hd_eq : d = 10 := by omega
  have hsB_eq : sB = 1 := by omega
  have hC's : C'.sum = 9 := by omega
  have hC'all : ∀ y ∈ C', y = 3 := by
    intro y hy
    have hy_le : y ≤ 3 := hC'_le3 y hy
    by_contra hne
    have hrest_le : (C'.erase y).sum ≤ (C'.erase y).card * 3 := by
      have hle : ∀ z ∈ C'.erase y, z ≤ 3 := fun z hz => hC'_le3 z (Multiset.mem_of_mem_erase hz)
      simpa [smul_eq_mul] using Multiset.sum_le_card_nsmul (C'.erase y) 3 hle
    have hcs : (C'.erase y).sum + y = 9 := by
      have := congrArg Multiset.sum (Multiset.cons_erase hy); rw [Multiset.sum_cons] at this; omega
    have hcc : (C'.erase y).card = 2 := by
      rw [Multiset.card_erase_of_mem hy]; simp only [Nat.pred_eq_sub_one]; omega
    omega
  have hC'_rep : C' = Multiset.replicate 3 3 := Multiset.eq_replicate.mpr ⟨hC'c, hC'all⟩
  have hC_eq : C = 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 1 1 := by
    have h1 : C = 1 ::ₘ C' := (Multiset.cons_erase h1C).symm
    rw [h1, hC'_rep]; decide
  have hB_eq' : B = 3 ::ₘ 3 ::ₘ 3 ::ₘ Multiset.replicate 1 1 := by
    rw [hB_eq, hp3, hq3', ht3, hsB_eq]
  rw [hS_eq, hB_eq', hC_eq]
  exact realizable_cast hd_eq.symm (h2r1_h1_s1B_w3v3 hP3 hPQ (by omega))

private lemma h2r1_h1_stratum1_alleq {d P Q S p q t sB v : ℕ} {B C : Multiset ℕ}
    (hP3 : 3 ≤ P) (hQ5 : 5 ≤ Q) (hPQ : P ≤ Q) (hS2 : 2 ≤ S) (hAsum : P + Q + S = d)
    (hB : Branch d B) (hC : Branch d C) (hC4 : 4 ≤ C.card) (hBC_card : B.card + C.card = P + Q)
    (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hsB1 : 1 ≤ sB)
    (hB_eq : B = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate sB 1) (hBcard : B.card = sB + 3)
    (h1B : 1 ∈ B) (h1C : 1 ∈ C) (ht_mem : t ∈ B) (hv_mem : v ∈ C)
    (hv3 : 3 ≤ v) (hv_max : ∀ y ∈ C, y ≤ v) (htv7 : 7 ≤ t + v)
    (hallB : ∀ x ∈ (B.erase t).erase 1, t ≤ x) (hallC : ∀ y ∈ (C.erase v).erase 1, v ≤ y) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = P ::ₘ Q ::ₘ Multiset.replicate S 1 ∧
      fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have h1B' : 1 ∈ B.erase t := (Multiset.mem_erase_of_ne (by omega)).mpr h1B
  have h1C' : 1 ∈ C.erase v := (Multiset.mem_erase_of_ne (by omega)).mpr h1C
  have hB_er : (B.erase t).erase 1 = p ::ₘ q ::ₘ Multiset.replicate (sB - 1) 1 := by
    have h1 : B = t ::ₘ 1 ::ₘ (B.erase t).erase 1 := by
      rw [Multiset.cons_erase h1B', Multiset.cons_erase ht_mem]
    have h2 : B = t ::ₘ 1 ::ₘ p ::ₘ q ::ₘ Multiset.replicate (sB - 1) 1 := by
      rw [hB_eq]
      have hrep : Multiset.replicate sB 1 = 1 ::ₘ Multiset.replicate (sB - 1) 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel hsB1, Multiset.replicate_succ]
      rw [hrep]; apply Multiset.ext.mpr; intro m
      simp only [Multiset.count_cons]; omega
    exact (Multiset.cons_inj_right 1).mp ((Multiset.cons_inj_right t).mp (h1.symm.trans h2))
  have hsB_eq1 : sB = 1 := by
    by_contra hne
    have h1in : 1 ∈ (B.erase t).erase 1 := by
      rw [hB_er]
      exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩))
    have := hallB 1 h1in; omega
  have hp_eqt : p = t := by
    have := hallB p (by rw [hB_er]; simp); omega
  have hq_eqt : q = t := by
    have := hallB q (by rw [hB_er]; simp); omega
  have hB_all : B = t ::ₘ t ::ₘ t ::ₘ Multiset.replicate 1 1 := by
    rw [hB_eq, hp_eqt, hq_eqt, hsB_eq1]
  set rc := C.card - 1
  have hC_er_rep : (C.erase v).erase 1 = Multiset.replicate (rc - 1) v := by
    apply Multiset.eq_replicate.mpr
    refine ⟨?_, fun y hy => ?_⟩
    · rw [Multiset.card_erase_of_mem h1C', Multiset.card_erase_of_mem hv_mem]
      simp only [Nat.pred_eq_sub_one]; omega
    · have h1 := hallC y hy
      have h2 := hv_max y (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hy))
      omega
  have hC_all : C = Multiset.replicate rc v + Multiset.replicate 1 1 := by
    have h1 : C = v ::ₘ 1 ::ₘ (C.erase v).erase 1 := by
      rw [Multiset.cons_erase h1C', Multiset.cons_erase hv_mem]
    rw [h1, hC_er_rep]
    apply Multiset.ext.mpr; intro m
    simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_replicate]
    split_ifs <;> omega
  have hBsum_all : 3 * t + 1 = d := by
    have := congrArg Multiset.sum hB_all; simp [hB.2.1] at this; omega
  have hCsum_all : rc * v + 1 = d := by
    have := congrArg Multiset.sum hC_all; simp [hC.2.1] at this; omega
  rw [hB_all, hC_all]
  exact h2r1_h1_s1B_alleq hP3 hQ5 hPQ hS2 hAsum (by omega) hv3 htv7 (by omega)
    hBsum_all hCsum_all (by omega)

private lemma h2r1_h1_stratum1_core {d : ℕ} {A B C : Multiset ℕ}
    (hd10 : 10 ≤ d) (hA : Branch d A) (hB : Branch d B) (hC : Branch d C)
    (hA4 : 4 ≤ A.card) (hB4 : 4 ≤ B.card) (hC4 : 4 ≤ C.card)
    (heuler : A.card + B.card + C.card = d + 2)
    (hA6 : A.card + 6 ≤ d) (hB6 : B.card + 6 ≤ d) (_hC6 : C.card + 6 ≤ d)
    (hAr2 : (A.filter (2 ≤ ·)).card = 2)
    (hBr3 : (B.filter (2 ≤ ·)).card = 3) (hB2le1 : B.count 2 ≤ 1)
    (hCr2 : 2 ≤ (C.filter (2 ≤ ·)).card) (h1C : 1 ∈ C) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = A ∧ fullCycleType y = B ∧ fullCycleType z = C ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases a_split_r2 hA hAr2 with ⟨P, Q, hP2, hPQ, hA_eq⟩
  set S := A.count 1
  have hAcard : A.card = S + 2 := by
    have := congrArg Multiset.card hA_eq; simp at this; omega
  have hAsum : P + Q + S = d := by
    have := congrArg Multiset.sum hA_eq; simp [hA.2.1] at this; omega
  have hS2 : 2 ≤ S := by omega
  have hPQ8 : 8 ≤ P + Q := by omega
  have hBC_card : B.card + C.card = P + Q := by omega
  rcases a_split_r3 hB hB4 hBr3 hB2le1 with ⟨p, q, t, sB, hp2, hpq, hq3, hqt, hsB1, hB_eq, hBsum, hBcard⟩
  have h1B : 1 ∈ B := by
    rw [hB_eq]
    exact Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
      (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)))
  have hC_ne : C ≠ 0 := Multiset.card_pos.mp (by omega)
  have hC_fin : C.toFinset.Nonempty := Multiset.toFinset_nonempty.mpr hC_ne
  set v := C.toFinset.max' hC_fin
  have hv_mem : v ∈ C := Multiset.mem_toFinset.mp (Finset.max'_mem _ hC_fin)
  have hv_max : ∀ y ∈ C, y ≤ v := fun y hy => Finset.le_max' _ y (Multiset.mem_toFinset.mpr hy)
  have hv2 : 2 ≤ v := by
    have hfilt_ne : (C.filter (2 ≤ ·)) ≠ 0 := Multiset.card_pos.mp (by omega)
    rcases Multiset.exists_mem_of_ne_zero hfilt_ne with ⟨y, hy⟩
    have hy' := Multiset.mem_filter.mp hy
    exact le_trans hy'.2 (hv_max y hy'.1)
  by_cases hv_eq2 : v = 2
  · set rc := C.count 2
    set c1 := C.count 1
    have hC_eq : C = Multiset.replicate rc 2 + Multiset.replicate c1 1 := by
      apply Multiset.ext.mpr; intro m
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases hm2 : m = 2
      · subst hm2; simp [rc]
      · by_cases hm1 : m = 1
        · subst hm1; simp [c1]
        · simp [show (2 : ℕ) ≠ m by omega, show (1 : ℕ) ≠ m by omega]
          exact fun hm => by have := hC.1 m hm; have := hv_max m hm; omega
    have hCcard : rc + c1 = C.card := by
      have := congrArg Multiset.card hC_eq; simp at this; omega
    have hCsum : 2 * rc + c1 = d := by
      have := congrArg Multiset.sum hC_eq; simp [hC.2.1] at this; omega
    have hc1_1 : 1 ≤ c1 := Multiset.count_pos.mpr h1C
    rw [hA_eq, hB_eq, hC_eq]
    exact h2r1_h1_s1A hP2 hPQ hS2 hAsum hp2 (by omega) (by omega) hsB1 hBsum hc1_1 hCsum (by omega)
  · have hv3 : 3 ≤ v := by omega
    have ht_mem : t ∈ B := by rw [hB_eq]; simp
    have ht_max : ∀ x ∈ B, x ≤ t := fun x hx => by
      rw [hB_eq] at hx
      rcases Multiset.mem_cons.mp hx with rfl | hx
      · omega
      · rcases Multiset.mem_cons.mp hx with rfl | hx
        · omega
        · rcases Multiset.mem_cons.mp hx with rfl | hx
          · omega
          · rw [(Multiset.mem_replicate.mp hx).2]; omega
    by_cases hP_eq2 : P = 2
    · rw [hA_eq, hP_eq2]
      exact h2r1_h1_s1B_P2 (by omega) hS2 (by omega) hB hC (by omega) hB4 hC4 h1B h1C ht_mem (by omega) hv_mem hv3
    · have hP3 : 3 ≤ P := by omega
      by_cases hQ4 : Q ≤ 4
      · have hP_eq4 : P = 4 := by omega
        have hQ_eq4 : Q = 4 := by omega
        rw [hA_eq, hP_eq4, hQ_eq4]
        exact h2r1_h1_stratum1_PQ4 hS2 (by omega) hB hC (by omega) (by omega)
          hp2 hpq hq3 hqt hB_eq hBsum hBcard hCr2 h1C hv_mem hv3
      · have hQ5 : 5 ≤ Q := by omega
        by_cases htv6 : t + v ≤ 6
        · rw [hA_eq]
          exact h2r1_h1_stratum1_tv6 hd10 hP3 hPQ hS2 hAsum hC hC4 hB6 hBC_card
            hp2 hpq hq3 hqt hB_eq hBsum hBcard h1C hv3 hv_max htv6
        · have htv7 : 7 ≤ t + v := by omega
          by_cases hnot_eq : (∃ x ∈ (B.erase t).erase 1, x < t) ∨ (∃ y ∈ (C.erase v).erase 1, y < v)
          · rw [hA_eq]
            exact realizable_wv_ge7_not_alleq hP3 hQ5 hPQ hS2 hAsum hB hC hBC_card hB4 hC4
              h1B h1C ht_mem ht_max (by omega) hv_mem hv_max hv3 htv7 (by omega) hCr2 hnot_eq
          · push Not at hnot_eq
            rw [hA_eq]
            exact h2r1_h1_stratum1_alleq hP3 hQ5 hPQ hS2 hAsum hB hC hC4 hBC_card
              hpq hq3 hqt hsB1 hB_eq hBcard h1B h1C ht_mem hv_mem hv3 hv_max htv7 hnot_eq.1 hnot_eq.2

private lemma h2r1_h1_stratum1 {d : ℕ} {a b c : Multiset ℕ}
    (hd10 : 10 ≤ d) (ha : Branch d a) (hb : Branch d b) (hc : Branch d c)
    (ha4 : 4 ≤ a.card) (hab : a.card ≤ b.card) (hbc : b.card ≤ c.card)
    (heuler : a.card + b.card + c.card = d + 2) (hc6 : c.card + 6 ≤ d)
    (har3 : (a.filter (2 ≤ ·)).card = 3)
    (hbr2 : 2 ≤ (b.filter (2 ≤ ·)).card) (hcr2 : 2 ≤ (c.filter (2 ≤ ·)).card)
    (ha2le1 : a.count 2 ≤ 1) (h1b : 1 ∈ b) (h1c : 1 ∈ c)
    (hr2 : (b.filter (2 ≤ ·)).card = 2 ∨ (c.filter (2 ≤ ·)).card = 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases hr2 with hbr_eq2 | hcr_eq2
  · -- `(b, a, c)`: `realizable_rot_abc` + `realizable_swap_bc` gives `(a, b, c)` from `(b, a, c)`!
    have hcore := h2r1_h1_stratum1_core hd10 hb ha hc (by omega) ha4 (by omega)
      (by omega) (by omega) (by omega) hc6 hbr_eq2 har3 ha2le1 hcr2 h1c
    -- `(b, a, c)` -> swap bc -> `(b, c, a)` -> rot^2 -> `(a, b, c)`!
    exact realizable_rot_abc (realizable_rot_abc (realizable_swap_bc hcore))
  · -- `(c, a, b)` -> rot -> `(a, b, c)`!
    have hcore := h2r1_h1_stratum1_core hd10 hc ha hb (by omega) ha4 (by omega)
      (by omega) hc6 (by omega) (by omega) hcr_eq2 har3 ha2le1 hbr2 h1b
    exact realizable_rot_abc hcore

private lemma multiset_coe_append_eq {α : Type*} (l₁ l₂ : List α) :
    ((l₁ ++ l₂ : List α) : Multiset α) = (l₁ : Multiset α) + (l₂ : Multiset α) :=
  (Multiset.coe_add l₁ l₂).symm

private lemma multiset_cons_inj_right {α : Type*} (a : α) {s t : Multiset α}
    (h : a ::ₘ s = a ::ₘ t) : s = t :=
  (Multiset.cons_inj_right a).mp h

private lemma list_set_split {α : Type*} {l : List α} {idx : ℕ} {a : α} (hidx : idx < l.length) :
    l.set idx a = l.take idx ++ a :: l.drop (idx + 1) := by
  rw [List.set_eq_take_append_cons_drop, if_pos hidx]

private lemma multiset_bump_triple {a b c x y z : ℕ} (hz : 1 ≤ z)
    (h : ({a, b, c} : Multiset ℕ) = {x, y, z - 1}) :
    ({a + 1, b, c} : Multiset ℕ) = {x, y, z} ∨
    ({a, b + 1, c} : Multiset ℕ) = {x, y, z} ∨
    ({a, b, c + 1} : Multiset ℕ) = {x, y, z} := by
  have hmem : z - 1 ∈ ({a, b, c} : Multiset ℕ) := by rw [h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h1 | h2 | h3
  · left; have ha : a + 1 = z := by omega
    apply Multiset.ext.mpr; intro m
    have hc := congrArg (Multiset.count m) h
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc ⊢
    rw [ha]; rw [← h1] at hc; omega
  · right; left; have hb : b + 1 = z := by omega
    apply Multiset.ext.mpr; intro m
    have hc := congrArg (Multiset.count m) h
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc ⊢
    rw [hb]; rw [← h2] at hc; omega
  · right; right; have hc' : c + 1 = z := by omega
    apply Multiset.ext.mpr; intro m
    have hc := congrArg (Multiset.count m) h
    simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton] at hc ⊢
    rw [hc']; rw [← h3] at hc; omega

private lemma facesState_add_loop2_many {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (lp : Fin nb → Fin r → ℕ)
    (hlp : ∀ i t, 0 < lp i t → wTouch i t) :
    HasFacesState r (d + 2 * (∑ i, ∑ t, lp i t)) (s + (∑ i, ∑ t, lp i t)) nb nc
      (fun t => F t + ∑ i, lp i t)
      (fun i => bw i + 2 * ∑ t, lp i t) bc
      wTouch cTouch adj b_ext (Multiset.replicate (∑ i, ∑ t, lp i t) 2 + c_ext) := by
  suffices hgen : ∀ (n : ℕ) (lp : Fin nb → Fin r → ℕ),
      (∑ i, ∑ t, lp i t) = n → (∀ i t, 0 < lp i t → wTouch i t) →
      HasFacesState r (d + 2 * n) (s + n) nb nc
        (fun t => F t + ∑ i, lp i t)
        (fun i => bw i + 2 * ∑ t, lp i t) bc
        wTouch cTouch adj b_ext (Multiset.replicate n 2 + c_ext) by
    exact hgen (∑ i, ∑ t, lp i t) lp rfl hlp
  intro n
  induction n with
  | zero =>
    intro lp hsum _
    have h0 : ∀ i t, lp i t = 0 := fun i t => by
      have hi := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff.mp hi) t (Finset.mem_univ t)
    exact facesState_congr (d := d) (F := F) (bw := bw) (bc := bc) (by omega)
      (by funext t; simp [h0]) (by funext i; simp [h0]) rfl
      (fun _ _ ht => ht) (fun _ _ ht => ht) (fun _ _ ha => ha)
      (by simpa using h)
  | succ n ih =>
    intro lp hsum hlp'
    have hne : ∃ i : Fin nb, 0 < ∑ t, lp i t := by
      by_contra hall; push Not at hall
      have h0 : ∑ i, ∑ t, lp i t = 0 := Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hall i))
      omega
    rcases hne with ⟨i₀, hi₀⟩
    have hne_t : ∃ t : Fin r, 0 < lp i₀ t := by
      by_contra hall; push Not at hall
      have h0 : ∑ t, lp i₀ t = 0 := Finset.sum_eq_zero (fun t _ => Nat.eq_zero_of_le_zero (hall t))
      omega
    rcases hne_t with ⟨t₀, ht₀⟩
    let lp' : Fin nb → Fin r → ℕ := fun i t => if i = i₀ ∧ t = t₀ then lp i t - 1 else lp i t
    have hlp'_le : ∀ i t, lp' i t ≤ lp i t := fun i t => by dsimp only [lp']; split_ifs <;> omega
    have hsum_row : ∀ i, (∑ t, lp' i t) + (if i = i₀ then 1 else 0) = ∑ t, lp i t := fun i => by
      by_cases hi : i = i₀
      · subst hi
        have hsplit := Finset.add_sum_erase Finset.univ (fun t => lp' i t) (Finset.mem_univ t₀)
        have hsplit2 := Finset.add_sum_erase Finset.univ (fun t => lp i t) (Finset.mem_univ t₀)
        have her : ∑ t ∈ Finset.univ.erase t₀, lp' i t = ∑ t ∈ Finset.univ.erase t₀, lp i t :=
          Finset.sum_congr rfl (fun t ht => by simp [lp', (Finset.mem_erase.mp ht).1])
        have hval : lp' i t₀ = lp i t₀ - 1 := by simp [lp']
        simp only [↓reduceIte]; omega
      · simp only [hi, ↓reduceIte, add_zero]
        exact Finset.sum_congr rfl (fun t _ => by simp [lp', hi])
    have hsum_col : ∀ t, (∑ i, lp' i t) + (if t = t₀ then 1 else 0) = ∑ i, lp i t := fun t => by
      by_cases ht : t = t₀
      · subst ht
        have hsplit := Finset.add_sum_erase Finset.univ (fun i => lp' i t) (Finset.mem_univ i₀)
        have hsplit2 := Finset.add_sum_erase Finset.univ (fun i => lp i t) (Finset.mem_univ i₀)
        have her : ∑ i ∈ Finset.univ.erase i₀, lp' i t = ∑ i ∈ Finset.univ.erase i₀, lp i t :=
          Finset.sum_congr rfl (fun i hi => by simp [lp', (Finset.mem_erase.mp hi).1])
        have hval : lp' i₀ t = lp i₀ t - 1 := by simp [lp']
        simp only [↓reduceIte]; omega
      · simp only [ht, ↓reduceIte, add_zero]
        exact Finset.sum_congr rfl (fun i _ => by simp [lp', ht])
    have hsum' : ∑ i, ∑ t, lp' i t = n := by
      have htot : (∑ i, ∑ t, lp' i t) + 1 = ∑ i, ∑ t, lp i t := by
        have h1 : ∑ i : Fin nb, ((∑ t, lp' i t) + (if i = i₀ then 1 else 0)) = ∑ i, ∑ t, lp i t :=
          Finset.sum_congr rfl (fun i _ => hsum_row i)
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i₀ (fun _ => 1), if_pos (Finset.mem_univ i₀)] at h1
        exact h1
      omega
    have hprev := ih lp' hsum' (fun i t hpos => hlp' i t (lt_of_lt_of_le hpos (hlp'_le i t)))
    have hstep := facesState_add_loop2 hprev i₀ t₀ (hlp' i₀ t₀ ht₀)
    have hrep : ({2} : Multiset ℕ) + (Multiset.replicate n 2 + c_ext) =
        Multiset.replicate (n + 1) 2 + c_ext := by
      rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
    rw [hrep] at hstep
    exact facesState_congr (by omega)
      (by funext t; have hc := hsum_col t; by_cases ht : t = t₀
          · subst ht; simp only [↓reduceIte] at hc; simp only [Function.update_self]; omega
          · simp only [ht, ↓reduceIte, add_zero] at hc; simp only [Function.update_of_ne ht]; omega)
      (by funext i; have hr := hsum_row i; by_cases hi : i = i₀
          · subst hi; simp only [↓reduceIte] at hr; simp only [Function.update_self]; omega
          · simp only [hi, ↓reduceIte, add_zero] at hr; simp only [Function.update_of_ne hi]; omega)
      rfl (fun _ _ ht => ht) (fun _ _ ht => ht) (fun _ _ ha => ha) hstep

private lemma facesState_add_looped_12_pair {r d s nb nc : ℕ} {F : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext)
    (i₀ : Fin nb) (t₀ : Fin r) (hit : wTouch i₀ t₀) (lp : ℕ) :
    HasFacesState r (d + (2 + 2 * lp)) (s + lp) nb nc
      (Function.update F t₀ (F t₀ + (2 + lp)))
      (Function.update bw i₀ (bw i₀ + 1)) bc
      wTouch cTouch adj ({1 + 2 * lp} + b_ext) (Multiset.replicate (lp + 1) 2 + c_ext) := by
  have h1 := facesState_add_black_leaf h i₀ t₀ hit
  have h2 := facesState_add_white_leaf h1 (Fin.last nc) t₀ (by simp)
  have h3 := facesState_add_loop2_iter lp h2 (Fin.last nb) t₀ (by simp)
  have h4 := facesState_trim (nb₀ := nb) (nc₀ := nc) (by omega) (by omega) h3
  have hF : Function.update (Function.update (Function.update F t₀ (F t₀ + 1)) t₀
      (Function.update F t₀ (F t₀ + 1) t₀ + 1)) t₀
      (Function.update (Function.update F t₀ (F t₀ + 1)) t₀
        (Function.update F t₀ (F t₀ + 1) t₀ + 1) t₀ + lp) =
      Function.update F t₀ (F t₀ + (2 + lp)) := by
    simp [Function.update_self, Function.update_idem]; ring_nf
  have hbw_trim : (fun i : Fin nb => Function.update
      (Fin.snoc (α := fun _ => ℕ) (Function.update bw i₀ (bw i₀ + 1)) 1)
      (Fin.last nb) (Fin.snoc (α := fun _ => ℕ) (Function.update bw i₀ (bw i₀ + 1)) 1 (Fin.last nb) + 2 * lp)
      (Fin.castLE (by omega) i)) = Function.update bw i₀ (bw i₀ + 1) := by
    funext i
    have hne : (Fin.castLE (by omega) i : Fin (nb + 1)) ≠ Fin.last nb := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    rw [Function.update_of_ne hne]; exact Fin.snoc_castSucc _ _ _
  have hbc_trim : (fun j : Fin nc => Function.update (Fin.snoc (α := fun _ => ℕ) bc 1) (Fin.last nc)
      (Fin.snoc (α := fun _ => ℕ) bc 1 (Fin.last nc) + 1) (Fin.castLE (by omega) j)) = bc := by
    funext j
    have hne : (Fin.castLE (by omega) j : Fin (nc + 1)) ≠ Fin.last nc := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    rw [Function.update_of_ne hne]; exact Fin.snoc_castSucc _ _ _
  have hb_tail : (List.ofFn (fun i : Fin (nb + 1 - nb) =>
      Function.update (Fin.snoc (α := fun _ => ℕ) (Function.update bw i₀ (bw i₀ + 1)) 1)
        (Fin.last nb) (Fin.snoc (α := fun _ => ℕ) (Function.update bw i₀ (bw i₀ + 1)) 1 (Fin.last nb) + 2 * lp)
        ⟨nb + i.val, by omega⟩) : Multiset ℕ) = {1 + 2 * lp} := by
    have hlen : nb + 1 - nb = 1 := by omega
    have haux : ∀ (m : ℕ) (hm : m = 1) (f : Fin m → ℕ),
        f ⟨0, by omega⟩ = 1 + 2 * lp → (List.ofFn f : Multiset ℕ) = {1 + 2 * lp} := by
      rintro _ rfl f hf; rw [List.ofFn_succ, List.ofFn_zero]; exact congrArg (fun x => ({x} : Multiset ℕ)) hf
    exact haux (nb + 1 - nb) hlen _ (by
      rw [show (⟨nb + (⟨0, by omega⟩ : Fin (nb + 1 - nb)).val, by omega⟩ : Fin (nb + 1)) = Fin.last nb from rfl,
          Function.update_self, Fin.snoc_last])
  have hc_tail : (List.ofFn (fun j : Fin (nc + 1 - nc) =>
      Function.update (Fin.snoc (α := fun _ => ℕ) bc 1) (Fin.last nc)
        (Fin.snoc (α := fun _ => ℕ) bc 1 (Fin.last nc) + 1)
        ⟨nc + j.val, by omega⟩) : Multiset ℕ) = {2} := by
    have hlen : nc + 1 - nc = 1 := by omega
    have haux : ∀ (m : ℕ) (hm : m = 1) (f : Fin m → ℕ),
        f ⟨0, by omega⟩ = 2 → (List.ofFn f : Multiset ℕ) = {2} := by
      rintro _ rfl f hf; rw [List.ofFn_succ, List.ofFn_zero]; exact congrArg (fun x => ({x} : Multiset ℕ)) hf
    exact haux (nc + 1 - nc) hlen _ (by
      rw [show (⟨nc + (⟨0, by omega⟩ : Fin (nc + 1 - nc)).val, by omega⟩ : Fin (nc + 1)) = Fin.last nc from rfl,
          Function.update_self, Fin.snoc_last])
  have hc_ext_eq : ({2} : Multiset ℕ) + (Multiset.replicate lp 2 + c_ext) =
      Multiset.replicate (lp + 1) 2 + c_ext := by
    rw [Multiset.replicate_succ]; simp only [← Multiset.singleton_add]; abel
  rw [hF, hbw_trim, hbc_trim, hb_tail, hc_tail, hc_ext_eq] at h4
  refine facesState_congr (by omega) rfl rfl rfl ?_ ?_ ?_ h4
  · intro i t hit'
    show (Fin.snoc (α := fun _ => Fin r → Prop) wTouch (fun t => t = t₀)) (Fin.castLE (by omega) i) t
    rw [show (Fin.castLE (by omega) i : Fin (nb + 1)) = Fin.castSucc i from rfl, Fin.snoc_castSucc]
    exact hit'
  · intro j t hjt'
    show (Fin.snoc (α := fun _ => Fin r → Prop) cTouch (fun t => t = t₀)) (Fin.castLE (by omega) j) t
    rw [show (Fin.castLE (by omega) j : Fin (nc + 1)) = Fin.castSucc j from rfl, Fin.snoc_castSucc]
    exact hjt'
  · intro i j hij
    rw [show (Fin.castLE (by omega) i : Fin (nb + 1)) = Fin.castSucc i from rfl,
        show (Fin.castLE (by omega) j : Fin (nc + 1)) = Fin.castSucc j from rfl,
        Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    exact hij

private lemma facesState_add_looped_12_list :
    ∀ (lps : List ℕ) {r d s nb nc : ℕ} {F : Fin r → ℕ}
      {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
      {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
      {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
      (t₀ : Fin r) (eb : Fin nb → ℕ),
      HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext →
      (∀ i, 0 < eb i → wTouch i t₀) →
      (∑ i, eb i) = lps.length →
      HasFacesState r (d + 2 * lps.length + 2 * lps.sum) (s + lps.sum) nb nc
        (Function.update F t₀ (F t₀ + (2 * lps.length + lps.sum)))
        (fun i => bw i + eb i) bc
        wTouch cTouch adj
        ((lps.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + b_ext)
        (Multiset.replicate (lps.length + lps.sum) 2 + c_ext) := by
  intro lps
  induction lps with
  | nil =>
    intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext t₀ eb h _ hsum
    have h0 : ∀ i, eb i = 0 := fun i => (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    exact facesState_congr (d := d) (F := F) (bw := bw) (bc := bc) (by simp)
      (by simp [Function.update_eq_self]) (by funext i; simp [h0]) rfl
      (fun _ _ ht => ht) (fun _ _ ht => ht) (fun _ _ ha => ha) (by simpa using h)
  | cons lp rest ih =>
    intro r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext t₀ eb h hwt hsum
    have hne : ∃ i : Fin nb, 0 < eb i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i, eb i = 0 := Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hall i))
      simp at hsum; omega
    rcases hne with ⟨i₀, hi₀⟩
    let eb' : Fin nb → ℕ := Function.update eb i₀ (eb i₀ - 1)
    have heb'_sum : ∑ i, eb' i = rest.length := by
      have h1 := Finset.add_sum_erase Finset.univ eb' (Finset.mem_univ i₀)
      have h2 := Finset.add_sum_erase Finset.univ eb (Finset.mem_univ i₀)
      have her : ∑ i ∈ Finset.univ.erase i₀, eb' i = ∑ i ∈ Finset.univ.erase i₀, eb i :=
        Finset.sum_congr rfl (fun i hi => Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _)
      have hv : eb' i₀ = eb i₀ - 1 := Function.update_self _ _ _
      simp at hsum; omega
    have h1 := facesState_add_looped_12_pair h i₀ t₀ (hwt i₀ hi₀) lp
    have h2 := ih t₀ eb' h1 (fun i hi => by
      by_cases heq : i = i₀
      · subst heq; exact hwt i hi₀
      · dsimp only [eb'] at hi; rw [Function.update_of_ne heq] at hi; exact hwt i hi) heb'_sum
    have hF_eq : Function.update (Function.update F t₀ (F t₀ + (2 + lp))) t₀
        (Function.update F t₀ (F t₀ + (2 + lp)) t₀ + (2 * rest.length + rest.sum)) =
        Function.update F t₀ (F t₀ + (2 * (lp :: rest).length + (lp :: rest).sum)) := by
      simp [Function.update_self, Function.update_idem]; ring_nf
    have hbw_eq : (fun i => Function.update bw i₀ (bw i₀ + 1) i + eb' i) = fun i => bw i + eb i := by
      funext i; by_cases heq : i = i₀
      · subst heq; simp [eb', Function.update_self]; omega
      · simp [eb', Function.update_of_ne heq]
    have hb_eq : (rest.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + ({1 + 2 * lp} + b_ext) =
        ((lp :: rest).map (fun lp => 1 + 2 * lp) : Multiset ℕ) + b_ext := by
      simp only [List.map_cons, multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    have hc_eq : Multiset.replicate (rest.length + rest.sum) 2 + (Multiset.replicate (lp + 1) 2 + c_ext) =
        Multiset.replicate ((lp :: rest).length + (lp :: rest).sum) 2 + c_ext := by
      rw [← add_assoc, ← Multiset.replicate_add]
      congr 2; simp; omega
    have hs_eq : s + lp + rest.sum = s + (lp :: rest).sum := by simp; omega
    rw [hF_eq, hbw_eq, hb_eq, hc_eq, hs_eq] at h2
    exact facesState_cast (by simp; omega) h2

private lemma peel_faces_balanced (s : ℕ) :
    ∀ {p q t : ℕ}, 2 ≤ p → p ≤ q → q ≤ t → 6 + s ≤ p + q + t →
    ∃ f1 f2 f3 d1 d2 d3 : ℕ,
      2 ≤ f1 ∧ f1 ≤ f2 ∧ f2 ≤ f3 ∧ d1 + d2 + d3 = s ∧
      ({f1 + d1, f2 + d2, f3 + d3} : Multiset ℕ) = {p, q, t} := by
  induction s with
  | zero =>
    intro p q t hp hpq hqt _
    exact ⟨p, q, t, 0, 0, 0, hp, hpq, hqt, rfl, by simp⟩
  | succ s ih =>
    intro p q t hp hpq hqt hsum
    have ht3 : 3 ≤ t := by omega
    by_cases hqt' : q ≤ t - 1
    · rcases ih hp hpq hqt' (by omega) with ⟨f1, f2, f3, d1, d2, d3, hf1, h12, h23, hd, hms⟩
      rcases multiset_bump_triple (by omega) hms with h1 | h2 | h3
      · exact ⟨f1, f2, f3, d1 + 1, d2, d3, hf1, h12, h23, by omega, by simpa only [← Nat.add_assoc] using h1⟩
      · exact ⟨f1, f2, f3, d1, d2 + 1, d3, hf1, h12, h23, by omega, by simpa only [← Nat.add_assoc] using h2⟩
      · exact ⟨f1, f2, f3, d1, d2, d3 + 1, hf1, h12, h23, by omega, by simpa only [← Nat.add_assoc] using h3⟩
    · have hq_eq : q = t := by omega
      by_cases hp_le : p ≤ t - 1
      · rcases ih (p := p) (q := t - 1) (t := t) hp hp_le (by omega) (by omega) with
          ⟨f1, f2, f3, d1, d2, d3, hf1, h12, h23, hd, hms⟩
        have hms' : ({f1 + d1, f2 + d2, f3 + d3} : Multiset ℕ) = {p, t, t - 1} := by
          rw [hms]; apply Multiset.ext.mpr; intro m
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
        rcases multiset_bump_triple (by omega) hms' with h1 | h2 | h3
        · exact ⟨f1, f2, f3, d1 + 1, d2, d3, hf1, h12, h23, by omega, by
            rw [hq_eq]; simpa only [← Nat.add_assoc] using h1⟩
        · exact ⟨f1, f2, f3, d1, d2 + 1, d3, hf1, h12, h23, by omega, by
            rw [hq_eq]; simpa only [← Nat.add_assoc] using h2⟩
        · exact ⟨f1, f2, f3, d1, d2, d3 + 1, hf1, h12, h23, by omega, by
            rw [hq_eq]; simpa only [← Nat.add_assoc] using h3⟩
      · have hp_eq : p = t := by omega
        rcases ih (p := t - 1) (q := t) (t := t) (by omega) (by omega) le_rfl (by omega) with
          ⟨f1, f2, f3, d1, d2, d3, hf1, h12, h23, hd, hms⟩
        have hms' : ({f1 + d1, f2 + d2, f3 + d3} : Multiset ℕ) = {t, t, t - 1} := by
          rw [hms]; apply Multiset.ext.mpr; intro m
          simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
        rcases multiset_bump_triple (by omega) hms' with h1 | h2 | h3
        · exact ⟨f1, f2, f3, d1 + 1, d2, d3, hf1, h12, h23, by omega, by
            rw [hp_eq, hq_eq]; simpa only [← Nat.add_assoc] using h1⟩
        · exact ⟨f1, f2, f3, d1, d2 + 1, d3, hf1, h12, h23, by omega, by
            rw [hp_eq, hq_eq]; simpa only [← Nat.add_assoc] using h2⟩
        · exact ⟨f1, f2, f3, d1, d2, d3 + 1, hf1, h12, h23, by omega, by
            rw [hp_eq, hq_eq]; simpa only [← Nat.add_assoc] using h3⟩

private lemma fig8_realize_s2A {d p q t s w rb b1 c2 c1 k1 k2 m0 m1 m2 x0 y0 x1 y1 x2 y2 d0 d1 d2 : ℕ}
    (hk1 : 2 ≤ k1) (hk2 : 2 ≤ k2)
    (hrb3 : 3 ≤ rb) (hM_le : k1 + k2 ≤ rb + 1) (hM_c2 : k1 + k2 + s ≤ c2)
    (hd_sum : d0 + d1 + d2 = s) (hd_eq : 2 * c2 + c1 = d) (hw_eq : w = 2 * s + b1 + c1 + 4)
    (hc2_eq : c2 = rb + b1 + s + 1)
    (hx_sum : x0 + x1 + x2 = (rb - 1) - (k1 + k2 - 2)) (hy_sum : y0 + y1 + y2 = b1)
    (h20 : 2 * (x0 + y0) ≤ m0) (h21 : 2 * (x1 + y1) ≤ m1) (h22 : 2 * (x2 + y2) ≤ m2)
    (hs0 : 0 < m0 → 2 * x0 + y0 < m0) (hs1 : 0 < m1 → 2 * x1 + y1 < m1) (hs2 : 0 < m2 → 2 * x2 + y2 < m2)
    (hm_tot : m0 + m1 + m2 = 2 * (c2 - s - (k1 + k2)) + c1)
    (hf_ms : ({k1 + m0 + d0, k2 + m1 + d1, (k1 + k2) + m2 + d2} : Multiset ℕ) = {p, q, t}) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ (Multiset.replicate (rb - 1) 2 + Multiset.replicate b1 1) ∧
      fullCycleType z = Multiset.replicate c2 2 + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hbase := fig8_facesState (k₁ := k1) (k₂ := k2) (by omega) (by omega)
  let nb0 := k1 + k2 - 1
  let nc0 := k1 + k2
  have hnb0_pos : 0 < nb0 := by omega
  let e0 : Fin nb0 → ℕ := fun i => if i.val = 0 then m0 - (2 * x0 + y0) else 0
  let e1 : Fin nb0 → ℕ := fun i => if i.val = 0 then m1 - (2 * x1 + y1) else 0
  let e2 : Fin nb0 → ℕ := fun i => if i.val = 0 then m2 - (2 * x2 + y2) else 0
  have hsum_e : ∀ (v : ℕ), (∑ i : Fin nb0, if i.val = 0 then v else 0) = v := fun v => by
    have h0 : (⟨0, hnb0_pos⟩ : Fin nb0) ∈ Finset.univ := Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨0, hnb0_pos⟩]
    · simp
    · intro i _ hne; simp [Fin.ext_iff] at hne; simp [hne]
    · intro h; exact absurd h0 h
  have hgrow0 := facesState_grow_forest_face m0 (0 : Fin 3) e0 (fun _ => 0)
    (Multiset.replicate x0 2 + Multiset.replicate y0 1)
    (Multiset.replicate (x0 + y0) 2 + Multiset.replicate (m0 - 2 * (x0 + y0)) 1)
    hbase
    (fun i hi => by
      dsimp only [e0] at hi; split_ifs at hi with h0
      · left; exact h0
      · omega)
    (fun _ h => by omega)
    (by simp; omega)
    (fun x hx => by
      rcases Multiset.mem_add.mp hx with hx' | hx'
      · rw [(Multiset.mem_replicate.mp hx').2]; omega
      · rw [(Multiset.mem_replicate.mp hx').2]; omega)
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with hy' | hy'
      · rw [(Multiset.mem_replicate.mp hy').2]; omega
      · rw [(Multiset.mem_replicate.mp hy').2]; omega)
    (by simp [e0, hsum_e]; omega)
    (by simp; omega)
    (fun hm => by simp [e0, hsum_e]; have := hs0 hm; omega)
  rcases hgrow0 with ⟨nb1, nc1, hnb1, hnc1, bw1, bc1, _, _, _,
    hbw1_pre, hbc1_pre, hbw1_ms, hbc1_ms, hwt1_pre, _, _, _, _, hst1⟩
  have hst1t := facesState_trim hnb1 hnc1 hst1
  have htrim_b0 := tail_of_grow_pre hnb1 hbw1_pre hbw1_ms
  have htrim_c0 := tail_of_grow_pre hnc1 hbc1_pre hbc1_ms
  have hgrow1 := facesState_grow_forest_face m1 (1 : Fin 3) e1 (fun _ => 0)
    (Multiset.replicate x1 2 + Multiset.replicate y1 1)
    (Multiset.replicate (x1 + y1) 2 + Multiset.replicate (m1 - 2 * (x1 + y1)) 1)
    hst1t
    (fun i hi => by
      dsimp only [e1] at hi; split_ifs at hi with h0
      · exact hwt1_pre i 1 (Or.inl h0)
      · omega)
    (fun _ h => by omega)
    (by simp; omega)
    (fun x hx => by
      rcases Multiset.mem_add.mp hx with hx' | hx'
      · rw [(Multiset.mem_replicate.mp hx').2]; omega
      · rw [(Multiset.mem_replicate.mp hx').2]; omega)
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with hy' | hy'
      · rw [(Multiset.mem_replicate.mp hy').2]; omega
      · rw [(Multiset.mem_replicate.mp hy').2]; omega)
    (by simp [e1, hsum_e]; omega)
    (by simp; omega)
    (fun hm => by simp [e1, hsum_e]; have := hs1 hm; omega)
  rcases hgrow1 with ⟨nb2, nc2, hnb2, hnc2, bw2, bc2, _, _, _,
    hbw2_pre, hbc2_pre, hbw2_ms, hbc2_ms, hwt2_pre, _, _, _, _, hst2⟩
  have hst2t := facesState_trim hnb2 hnc2 hst2
  have htrim_b1 := tail_of_grow_pre hnb2 hbw2_pre hbw2_ms
  have htrim_c1 := tail_of_grow_pre hnc2 hbc2_pre hbc2_ms
  have hgrow2 := facesState_grow_forest_face m2 (2 : Fin 3) e2 (fun _ => 0)
    (Multiset.replicate x2 2 + Multiset.replicate y2 1)
    (Multiset.replicate (x2 + y2) 2 + Multiset.replicate (m2 - 2 * (x2 + y2)) 1)
    hst2t
    (fun i hi => by
      dsimp only [e2] at hi; split_ifs at hi with h0
      · exact hwt2_pre i 2 (hwt1_pre i 2 (Or.inl h0))
      · omega)
    (fun _ h => by omega)
    (by simp; omega)
    (fun x hx => by
      rcases Multiset.mem_add.mp hx with hx' | hx'
      · rw [(Multiset.mem_replicate.mp hx').2]; omega
      · rw [(Multiset.mem_replicate.mp hx').2]; omega)
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with hy' | hy'
      · rw [(Multiset.mem_replicate.mp hy').2]; omega
      · rw [(Multiset.mem_replicate.mp hy').2]; omega)
    (by simp [e2, hsum_e]; omega)
    (by simp; omega)
    (fun hm => by simp [e2, hsum_e]; have := hs2 hm; omega)
  rcases hgrow2 with ⟨nb3, nc3, hnb3, hnc3, bw3, bc3, _, _, _,
    hbw3_pre, hbc3_pre, hbw3_ms, hbc3_ms, hwt3_pre, _, _, _, _, hst3⟩
  have hst3t := facesState_trim hnb3 hnc3 hst3
  have htrim_b2 := tail_of_grow_pre hnb3 hbw3_pre hbw3_ms
  have htrim_c2 := tail_of_grow_pre hnc3 hbc3_pre hbc3_ms
  have h0_wt : ∀ t : Fin 3, _ := fun t => hwt3_pre ⟨0, hnb0_pos⟩ t (hwt2_pre ⟨0, hnb0_pos⟩ t (hwt1_pre ⟨0, hnb0_pos⟩ t (Or.inl rfl)))
  have hlp0 := facesState_add_loop2_iter d0 hst3t ⟨0, hnb0_pos⟩ 0 (h0_wt 0)
  have hlp1 := facesState_add_loop2_iter d1 hlp0 ⟨0, hnb0_pos⟩ 1 (h0_wt 1)
  have hlp2 := facesState_add_loop2_iter d2 hlp1 ⟨0, hnb0_pos⟩ 2 (h0_wt 2)
  rcases facesState_to_realizable (facesState_cast (d' := d) (by clear * - hd_sum hd_eq hc2_eq hm_tot hM_c2; omega) hlp2) with
    ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx]
    have hs_eq : 0 + d0 + d1 + d2 = s := by omega
    rw [hs_eq]
    rw [show (p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1) = ({p, q, t} : Multiset ℕ) + Multiset.replicate s 1
      by simp [Multiset.insert_eq_cons]]
    congr 1
  · rw [hfy, htrim_b2, htrim_b1, htrim_b0, add_zero]
    have hfn : ∀ i : Fin nb0, (Function.update (Function.update (Function.update
        (fun i : Fin nb0 => bw3 (Fin.castLE hnb3 i))
        ⟨0, hnb0_pos⟩ (bw3 (Fin.castLE hnb3 ⟨0, hnb0_pos⟩) + 2 * d0))
        ⟨0, hnb0_pos⟩ ((Function.update (fun i : Fin nb0 => bw3 (Fin.castLE hnb3 i))
          ⟨0, hnb0_pos⟩ (bw3 (Fin.castLE hnb3 ⟨0, hnb0_pos⟩) + 2 * d0)) ⟨0, hnb0_pos⟩ + 2 * d1))
        ⟨0, hnb0_pos⟩ ((Function.update (Function.update (fun i : Fin nb0 => bw3 (Fin.castLE hnb3 i))
          ⟨0, hnb0_pos⟩ (bw3 (Fin.castLE hnb3 ⟨0, hnb0_pos⟩) + 2 * d0))
          ⟨0, hnb0_pos⟩ ((Function.update (fun i : Fin nb0 => bw3 (Fin.castLE hnb3 i))
            ⟨0, hnb0_pos⟩ (bw3 (Fin.castLE hnb3 ⟨0, hnb0_pos⟩) + 2 * d0)) ⟨0, hnb0_pos⟩ + 2 * d1)) ⟨0, hnb0_pos⟩ + 2 * d2)) i =
        if i.val = 0 then w else 2 := fun i => by
      by_cases h0 : i = ⟨0, hnb0_pos⟩
      · subst h0
        simp only [Function.update_self, ↓reduceIte]
        rw [hbw3_pre ⟨0, hnb0_pos⟩, hbw2_pre ⟨0, hnb0_pos⟩, hbw1_pre ⟨0, hnb0_pos⟩]
        simp only [e0, e1, e2, ↓reduceIte]
        clear * - hd_sum hw_eq hc2_eq hx_sum hy_sum h20 h21 h22 hm_tot hM_le hM_c2 hk1 hk2 hrb3; omega
      · have hv : i.val ≠ 0 := fun hv => h0 (Fin.ext hv)
        simp only [Function.update_of_ne h0, hv, ↓reduceIte]
        rw [hbw3_pre i, hbw2_pre i, hbw1_pre i]; simp [e0, e1, e2, hv]
    have hsplit_ofFn : ∀ (n : ℕ) (hn : 0 < n),
        (List.ofFn (fun i : Fin n => if i.val = 0 then w else 2) : Multiset ℕ) =
        w ::ₘ Multiset.replicate (n - 1) 2 := by
      intro n hn; cases n with
      | zero => omega
      | succ n =>
        rw [List.ofFn_succ]
        have hfn' : (fun i : Fin n => if (Fin.succ i).val = 0 then w else 2) = fun _ => 2 := by
          funext i; simp
        rw [hfn', List.ofFn_const]
        simp only [Fin.val_zero, ↓reduceIte, Nat.add_sub_cancel]
        rfl
    rw [funext hfn, hsplit_ofFn nb0 hnb0_pos]
    apply Multiset.ext.mpr; intro m
    simp only [Multiset.count_add, Multiset.count_cons, Multiset.count_replicate]
    clear * - hx_sum hy_sum hM_le hrb3 hk1 hk2; split_ifs <;> omega
  · rw [hfz, htrim_c2, htrim_c1, htrim_c0, add_zero]
    have hbc_final : (List.ofFn (fun j : Fin nc0 => bc3 (Fin.castLE hnc3 j)) : Multiset ℕ) =
        Multiset.replicate nc0 2 := by
      have hfn : (fun j : Fin nc0 => bc3 (Fin.castLE hnc3 j)) = fun _ => 2 := by
        funext j; rw [hbc3_pre j, hbc2_pre j, hbc1_pre j]
      rw [hfn, List.ofFn_const]; rfl
    rw [hbc_final]
    apply Multiset.ext.mpr; intro m
    simp only [Multiset.count_add, Multiset.count_replicate]
    clear * - hd_sum hc2_eq hx_sum hy_sum h20 h21 h22 hm_tot hM_le hM_c2 hk1 hk2 hrb3
    split_ifs <;> omega

private lemma s2A_hex_xy {M g1 g2 g3 rb c2 s b1 b2_out m0 m1 m2 c1 : ℕ}
    (hb1 : 1 ≤ b1) (hc1 : 1 ≤ c1)
    (hM_rb : M ≤ rb + 1) (hM_tight : M < rb + 1 → M = g1 + g2 ∨ M = g3)
    (_hk1_le : m0 + m1 + M = g1 + g2 + m0 + m1 - (g1 + g2 - M))
    (hm0_eq : m0 + m1 = g1 + g2 - M) (hm2_eq : m2 = g3 - M)
    (hmtot : m0 + m1 + m2 = 2 * (c2 - s - M) + c1)
    (hpar : m0 / 2 + m1 / 2 + m2 / 2 ≥ c2 - s - M)
    (hb2_eq : b2_out = (rb - 1) - (M - 2)) (hkout : b2_out + b1 = c2 - s - M) :
    ∃ x0 y0 x1 y1 x2 y2 : ℕ,
      x0 + x1 + x2 = b2_out ∧ y0 + y1 + y2 = b1 ∧
      2 * (x0 + y0) ≤ m0 ∧ 2 * (x1 + y1) ≤ m1 ∧ 2 * (x2 + y2) ≤ m2 ∧
      (0 < m0 → 2 * x0 + y0 < m0) ∧ (0 < m1 → 2 * x1 + y1 < m1) ∧ (0 < m2 → 2 * x2 + y2 < m2) := by
  by_cases hb2_0 : b2_out = 0
  · obtain ⟨y0, hy0⟩ : ∃ y0, y0 = min b1 (m0 / 2) := ⟨_, rfl⟩
    obtain ⟨y1, hy1⟩ : ∃ y1, y1 = min (b1 - y0) (m1 / 2) := ⟨_, rfl⟩
    obtain ⟨y2, hy2⟩ : ∃ y2, y2 = b1 - y0 - y1 := ⟨_, rfl⟩
    refine ⟨0, y0, 0, y1, 0, y2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · clear * - hb2_0; omega
    · clear * - hy0 hy1 hy2; omega
    · clear * - hy0; omega
    · clear * - hy0 hy1; omega
    · clear * - hb2_0 hkout hpar hy0 hy1 hy2; omega
    · clear * - hy0; omega
    · clear * - hy0 hy1; omega
    · clear * - hb2_0 hkout hpar hy0 hy1 hy2; omega
  · have hM_lt : M < rb + 1 := by clear * - hM_rb hb2_eq hb2_0; omega
    rcases hM_tight hM_lt with hM12 | hM3
    · have hm01 : m0 = 0 ∧ m1 = 0 := by clear * - hm0_eq hM12; omega
      exact ⟨0, 0, 0, 0, b2_out, b1, by omega, by omega, by omega, by omega,
        by clear * - hm01 hmtot hkout hc1; omega, by omega, by omega,
        by clear * - hm01 hmtot hkout hb1 hc1; omega⟩
    · have hm2_0 : m2 = 0 := by clear * - hm2_eq hM3; omega
      by_cases hm0_even : 0 < m0 ∧ m0 % 2 = 0
      · obtain ⟨x0, hx0⟩ : ∃ x0, x0 = min b2_out (m0 / 2 - 1) := ⟨_, rfl⟩
        obtain ⟨x1, hx1⟩ : ∃ x1, x1 = b2_out - x0 := ⟨_, rfl⟩
        obtain ⟨y0, hy0⟩ : ∃ y0, y0 = 1 + min (b1 - 1) (m0 / 2 - 1 - x0) := ⟨_, rfl⟩
        obtain ⟨y1, hy1⟩ : ∃ y1, y1 = b1 - y0 := ⟨_, rfl⟩
        refine ⟨x0, y0, x1, y1, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · clear * - hx0 hx1; omega
        · clear * - hb1 hy0 hy1; omega
        · clear * - hm0_even hb1 hx0 hy0; omega
        · clear * - hm0_even hm2_0 hb1 hc1 hmtot hpar hkout hx0 hx1 hy0 hy1; omega
        · clear * - hm2_0; omega
        · clear * - hm0_even hb1 hx0 hy0; omega
        · clear * - hm0_even hm2_0 hb1 hc1 hmtot hpar hkout hx0 hx1 hy0 hy1; omega
        · clear * - hm2_0; omega
      · by_cases hm1_even : 0 < m1 ∧ m1 % 2 = 0
        · obtain ⟨x1, hx1⟩ : ∃ x1, x1 = min b2_out (m1 / 2 - 1) := ⟨_, rfl⟩
          obtain ⟨x0, hx0⟩ : ∃ x0, x0 = b2_out - x1 := ⟨_, rfl⟩
          obtain ⟨y1, hy1⟩ : ∃ y1, y1 = 1 + min (b1 - 1) (m1 / 2 - 1 - x1) := ⟨_, rfl⟩
          obtain ⟨y0, hy0⟩ : ∃ y0, y0 = b1 - y1 := ⟨_, rfl⟩
          have hm1_ge2 : 2 ≤ m1 := by clear * - hm1_even; omega
          refine ⟨x0, y0, x1, y1, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · clear * - hx0 hx1; omega
          · clear * - hb1 hy0 hy1; omega
          · clear * - hm0_even hm1_even hm2_0 hm1_ge2 hb1 hc1 hmtot hpar hkout hx0 hx1 hy0 hy1; omega
          · clear * - hm1_ge2 hb1 hx1 hy1; omega
          · clear * - hm2_0; omega
          · clear * - hm0_even hm1_even hm2_0 hm1_ge2 hb1 hc1 hmtot hpar hkout hx0 hx1 hy0 hy1; omega
          · clear * - hm1_ge2 hb1 hx1 hy1; omega
          · clear * - hm2_0; omega
        · obtain ⟨x0, hx0⟩ : ∃ x0, x0 = min b2_out (m0 / 2) := ⟨_, rfl⟩
          obtain ⟨x1, hx1⟩ : ∃ x1, x1 = b2_out - x0 := ⟨_, rfl⟩
          obtain ⟨y0, hy0⟩ : ∃ y0, y0 = min b1 (m0 / 2 - x0) := ⟨_, rfl⟩
          obtain ⟨y1, hy1⟩ : ∃ y1, y1 = b1 - y0 := ⟨_, rfl⟩
          refine ⟨x0, y0, x1, y1, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · clear * - hx0 hx1; omega
          · clear * - hy0 hy1; omega
          · clear * - hx0 hy0; omega
          · clear * - hm2_0 hpar hkout hx0 hx1 hy0 hy1; omega
          · clear * - hm2_0; omega
          · clear * - hm0_even hx0 hy0; omega
          · clear * - hm1_even hm2_0 hpar hkout hx0 hx1 hy0 hy1; omega
          · clear * - hm2_0; omega

private lemma s2A_solve_f {d p q t s w rb b1 c2 c1 g1 g2 g3 e1 e2 e3 M k1 k2 : ℕ}
    (hrb3 : 3 ≤ rb) (hb1 : 1 ≤ b1) (hc1 : 1 ≤ c1)
    (hdC : 2 * c2 + c1 = d) (hc2_eq : c2 = rb + b1 + s + 1)
    (hw_eq : w = 2 * s + b1 + c1 + 4)
    (hes : e1 + e2 + e3 = s) (hgs : g1 + g2 + g3 = 2 * (c2 - s) + c1)
    (hgms : ({g1 + e1, g2 + e2, g3 + e3} : Multiset ℕ) = {p, q, t})
    (hM4 : 4 ≤ M) (hM_le_g3 : M ≤ g3) (hM_le_g12 : M ≤ g1 + g2)
    (hM_le_rb : M ≤ rb + 1) (hM_le_c2 : M ≤ c2 - s)
    (hM_tight : M < rb + 1 → M = g1 + g2 ∨ M = g3)
    (hk1_2 : 2 ≤ k1) (hk2_2 : 2 ≤ k2) (hk1_le : k1 ≤ g1) (hk2_le : k2 ≤ g2)
    (hk_sum : k1 + k2 = M)
    (hpar : c1 ≥ 2 ∨ ¬ ((g1 - k1) % 2 = 1 ∧ (g2 - k2) % 2 = 1 ∧ (g3 - M) % 2 = 1)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ (Multiset.replicate (rb - 1) 2 + Multiset.replicate b1 1) ∧
      fullCycleType z = Multiset.replicate c2 2 + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  obtain ⟨m0, m1, m2, hm0, hm1, hm2⟩ : ∃ m0 m1 m2, m0 = g1 - k1 ∧ m1 = g2 - k2 ∧ m2 = g3 - M :=
    ⟨_, _, _, rfl, rfl, rfl⟩
  have hmtot : m0 + m1 + m2 = 2 * (c2 - s - M) + c1 := by
    clear * - hgs hM_le_g3 hM_le_c2 hk1_le hk2_le hk_sum hm0 hm1 hm2; omega
  have hpar' : m0 / 2 + m1 / 2 + m2 / 2 ≥ c2 - s - M := by
    rw [← hm0, ← hm1, ← hm2] at hpar
    clear * - hc1 hmtot hpar; omega
  obtain ⟨b2_out, hb2_eq⟩ : ∃ b2_out, b2_out = (rb - 1) - (M - 2) := ⟨_, rfl⟩
  have hkout : b2_out + b1 = c2 - s - M := by
    clear * - hc2_eq hrb3 hM4 hM_le_rb hM_le_c2 hb2_eq; omega
  rcases s2A_hex_xy hb1 hc1 hM_le_rb hM_tight
      (by clear * - hM_le_g12 hk1_le hk2_le hk_sum hm0 hm1; omega)
      (by clear * - hM_le_g12 hk1_le hk2_le hk_sum hm0 hm1; omega)
      hm2 hmtot hpar' hb2_eq hkout with
    ⟨x0, y0, x1, y1, x2, y2, hx, hy, h20, h21, h22, hs0, hs1, hs2⟩
  exact fig8_realize_s2A hk1_2 hk2_2 hrb3 (by clear * - hk_sum hM_le_rb; omega)
    (by clear * - hk_sum hM_le_c2 hc2_eq; omega) hes hdC hw_eq hc2_eq
    (by clear * - hx hb2_eq hk_sum; omega) hy h20 h21 h22 hs0 hs1 hs2
    (by clear * - hmtot hk_sum; omega)
    (by rw [hk_sum, show k1 + m0 = g1 by clear * - hk1_le hm0; omega,
            show k2 + m1 = g2 by clear * - hk2_le hm1; omega,
            show M + m2 = g3 by clear * - hM_le_g3 hm2; omega]; exact hgms)

private lemma h2r1_h1_s2A {d p q t s w rb b1 c2 c1 : ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (_hq3 : 3 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s)
    (hdA : p + q + t + s = d) (hrb3 : 3 ≤ rb) (hb1 : 1 ≤ b1) (hc1 : 1 ≤ c1)
    (hdC : 2 * c2 + c1 = d) (hc2_eq : c2 = rb + b1 + s + 1)
    (hw_eq : w = 2 * s + b1 + c1 + 4) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = w ::ₘ (Multiset.replicate (rb - 1) 2 + Multiset.replicate b1 1) ∧
      fullCycleType z = Multiset.replicate c2 2 + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases peel_faces_balanced s hp2 hpq hqt (by omega) with
    ⟨f1, f2, f3, d1, d2, d3, hf1, h12, h23, hds, hfms⟩
  have hsum_f : f1 + f2 + f3 = 2 * (c2 - s) + c1 := by
    have := congrArg Multiset.sum hfms
    simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at this
    clear * - this hds hdA hdC hc2_eq; omega
  obtain ⟨M, hM_eq⟩ : ∃ M, M = min f3 (min (f1 + f2) (min (rb + 1) (c2 - s))) := ⟨_, rfl⟩
  have hM4 : 4 ≤ M := by rw [hM_eq]; clear * - hf1 h12 h23 hsum_f hrb3 hb1 hc1 hc2_eq; omega
  have hM_le_f3 : M ≤ f3 := by rw [hM_eq]; omega
  have hM_le_f12 : M ≤ f1 + f2 := by rw [hM_eq]; omega
  have hM_le_rb : M ≤ rb + 1 := by rw [hM_eq]; omega
  have hM_le_c2 : M ≤ c2 - s := by rw [hM_eq]; omega
  have hM_tight : M < rb + 1 → M = f1 + f2 ∨ M = f3 := by
    intro hlt; rw [hM_eq] at hlt ⊢; clear * - hlt hc2_eq hb1; omega
  obtain ⟨k1, k2, hk1_eq, hk2_eq⟩ : ∃ k1 k2, k1 = min f1 (M - 2) ∧ k2 = M - min f1 (M - 2) :=
    ⟨_, _, rfl, rfl⟩
  have hk1_2 : 2 ≤ k1 := by clear * - hf1 hM4 hk1_eq; omega
  have hk2_2 : 2 ≤ k2 := by clear * - hf1 hM4 hk1_eq hk2_eq; omega
  have hk1_le : k1 ≤ f1 := by clear * - hk1_eq; omega
  have hk2_le : k2 ≤ f2 := by clear * - h12 hM_le_f12 hM4 hk1_eq hk2_eq; omega
  have hk_sum : k1 + k2 = M := by clear * - hM4 hk1_eq hk2_eq; omega
  by_cases hok : c1 ≥ 2 ∨ ¬ ((f1 - k1) % 2 = 1 ∧ (f2 - k2) % 2 = 1 ∧ (f3 - M) % 2 = 1)
  · exact s2A_solve_f hrb3 hb1 hc1 hdC hc2_eq hw_eq hds hsum_f hfms
      hM4 hM_le_f3 hM_le_f12 hM_le_rb hM_le_c2 hM_tight hk1_2 hk2_2 hk1_le hk2_le hk_sum hok
  · have hc1_eq : c1 = 1 := by clear * - hc1 hok; omega
    have hodd : (f1 - k1) % 2 = 1 ∧ (f2 - k2) % 2 = 1 ∧ (f3 - M) % 2 = 1 := by
      clear * - hok; omega
    have hM_rb : M = rb + 1 := by
      have hlt_f3 : M < f3 := by clear * - hM_le_f3 hodd; omega
      have hlt_f12 : M < f1 + f2 := by clear * - hk1_le hk2_le hk_sum hodd; omega
      by_contra hne; exact (hM_tight (by clear * - hM_le_rb hne; omega)).elim (by omega) (by omega)
    have hf3_ge : rb + 2 ≤ f3 := by clear * - hM_rb hM_le_f3 hodd; omega
    have hk1_val : k1 = rb - 1 := by clear * - hk1_eq hM_rb hodd hk1_le; omega
    have hk2_val : k2 = 2 := by clear * - hk_sum hM_rb hk1_val hrb3; omega
    have hf1_ge : rb ≤ f1 := by clear * - hk1_le hk1_val hodd; omega
    have hodd' : (f1 - (rb - 1)) % 2 = 1 ∧ (f2 - 2) % 2 = 1 ∧ (f3 - (rb + 1)) % 2 = 1 := by
      rwa [hk1_val, hk2_val, hM_rb] at hodd
    have hcall : ∀ (g1 g2 g3 e1 e2 e3 : ℕ),
        e1 + e2 + e3 = s → g1 + g2 + g3 = 2 * (c2 - s) + c1 →
        ({g1 + e1, g2 + e2, g3 + e3} : Multiset ℕ) = {p, q, t} →
        rb - 1 ≤ g1 → 2 ≤ g2 → rb + 1 ≤ g3 →
        ¬ ((g1 - (rb - 1)) % 2 = 1 ∧ (g2 - 2) % 2 = 1 ∧ (g3 - (rb + 1)) % 2 = 1) →
        ∃ x y z : Perm (Fin d),
          fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
          fullCycleType y = w ::ₘ (Multiset.replicate (rb - 1) 2 + Multiset.replicate b1 1) ∧
          fullCycleType z = Multiset.replicate c2 2 + Multiset.replicate c1 1 ∧
          x * y * z = 1 ∧ Transitive x y z :=
      fun g1 g2 g3 e1 e2 e3 hes hgs hgms hg1 hg2 hg3 hnp =>
        s2A_solve_f (M := rb + 1) (k1 := rb - 1) (k2 := 2)
          hrb3 hb1 hc1 hdC hc2_eq hw_eq hes hgs hgms
          (by clear * - hrb3; omega) hg3 (by clear * - hg1 hg2 hrb3; omega)
          le_rfl (by clear * - hc2_eq hb1; omega) (fun h => by omega)
          (by clear * - hrb3; omega) le_rfl hg1 hg2 (by clear * - hrb3; omega) (Or.inr hnp)
    have hms_swap12 : ∀ a b c : ℕ, ({b, a, c} : Multiset ℕ) = {a, b, c} := fun a b c => by
      apply Multiset.ext.mpr; intro m
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
    have hms_swap23 : ∀ a b c : ℕ, ({a, c, b} : Multiset ℕ) = {a, b, c} := fun a b c => by
      apply Multiset.ext.mpr; intro m
      simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
    by_cases hd3_pos : 1 ≤ d3
    · by_cases hf12_eq : f1 = f2
      · exact hcall (f2 - 1) f1 (f3 + 1) (d2 + 1) d1 (d3 - 1)
          (by clear * - hds hd3_pos; omega) (by clear * - hsum_f hf1 h12; omega)
          (by rw [show f2 - 1 + (d2 + 1) = f2 + d2 by omega,
                  show f3 + 1 + (d3 - 1) = f3 + d3 by omega, hms_swap12]; exact hfms)
          (by clear * - hf1_ge hf12_eq; omega) (by clear * - hf1; omega)
          (by clear * - hf3_ge; omega) (by clear * - hodd' hf3_ge; omega)
      · exact hcall f1 (f2 - 1) (f3 + 1) d1 (d2 + 1) (d3 - 1)
          (by clear * - hds hd3_pos; omega) (by clear * - hsum_f hf1 h12; omega)
          (by rw [show f2 - 1 + (d2 + 1) = f2 + d2 by omega,
                  show f3 + 1 + (d3 - 1) = f3 + d3 by omega]; exact hfms)
          (by clear * - hf1_ge; omega) (by clear * - hf1 h12 hf12_eq; omega)
          (by clear * - hf3_ge; omega) (by clear * - hodd' hf3_ge; omega)
    · by_cases hd2_pos : 1 ≤ d2
      · by_cases hlt : f2 + 1 ≤ f3 - 1
        · exact hcall f1 (f2 + 1) (f3 - 1) d1 (d2 - 1) (d3 + 1)
            (by clear * - hds hd2_pos; omega) (by clear * - hsum_f hf3_ge; omega)
            (by rw [show f2 + 1 + (d2 - 1) = f2 + d2 by omega,
                    show f3 - 1 + (d3 + 1) = f3 + d3 by omega]; exact hfms)
            (by clear * - hf1_ge; omega) (by clear * - hf1 h12; omega)
            (by clear * - hf3_ge; omega) (by clear * - hodd' hf3_ge; omega)
        · by_cases hf23_eq : f2 = f3
          · exact hcall f1 (f3 - 1) (f2 + 1) d1 (d3 + 1) (d2 - 1)
              (by clear * - hds hd2_pos; omega) (by clear * - hsum_f hf3_ge; omega)
              (by rw [show f3 - 1 + (d3 + 1) = f3 + d3 by omega,
                      show f2 + 1 + (d2 - 1) = f2 + d2 by omega, hms_swap23]; exact hfms)
              (by clear * - hf1_ge; omega) (by clear * - hf3_ge hrb3; omega)
              (by clear * - hf3_ge hf23_eq; omega) (by clear * - hodd' hf3_ge hf23_eq; omega)
          · exact hcall (f1 - 1) f3 (f2 + 1) (d1 + 1) d3 (d2 - 1)
              (by clear * - hds hd2_pos; omega) (by clear * - hsum_f hf1; omega)
              (by rw [show f1 - 1 + (d1 + 1) = f1 + d1 by omega,
                      show f2 + 1 + (d2 - 1) = f2 + d2 by omega, hms_swap23]; exact hfms)
              (by clear * - hf1_ge; omega) (by clear * - hf3_ge hrb3; omega)
              (by clear * - h23 hlt hf3_ge; omega) (by clear * - hodd' hf1_ge; omega)
      · have hd1_pos : 1 ≤ d1 := by clear * - hs1 hds hd3_pos hd2_pos; omega
        by_cases h12' : f1 + 1 ≤ f2
        · exact hcall (f1 + 1) f2 (f3 - 1) (d1 - 1) d2 (d3 + 1)
            (by clear * - hds hd1_pos; omega) (by clear * - hsum_f hf3_ge; omega)
            (by rw [show f1 + 1 + (d1 - 1) = f1 + d1 by omega,
                    show f3 - 1 + (d3 + 1) = f3 + d3 by omega]; exact hfms)
            (by clear * - hf1_ge; omega) (by clear * - hf1 h12; omega)
            (by clear * - hf3_ge; omega) (by clear * - hodd' hf3_ge; omega)
        · by_cases h13' : f1 + 1 ≤ f3 - 1
          · exact hcall f2 (f1 + 1) (f3 - 1) d2 (d1 - 1) (d3 + 1)
              (by clear * - hds hd1_pos; omega) (by clear * - hsum_f hf3_ge; omega)
              (by rw [show f1 + 1 + (d1 - 1) = f1 + d1 by omega,
                      show f3 - 1 + (d3 + 1) = f3 + d3 by omega, hms_swap12]; exact hfms)
              (by clear * - hf1_ge h12; omega) (by clear * - hf1; omega)
              (by clear * - hf3_ge; omega) (by clear * - hodd' hf3_ge; omega)
          · by_cases hf13 : f1 = f3
            · exact hcall f2 (f3 - 1) (f1 + 1) d2 (d3 + 1) (d1 - 1)
                (by clear * - hds hd1_pos; omega) (by clear * - hsum_f hf3_ge; omega)
                (by rw [show f1 + 1 + (d1 - 1) = f1 + d1 by omega,
                        show f3 - 1 + (d3 + 1) = f3 + d3 by omega, hms_swap23, hms_swap12]; exact hfms)
                (by clear * - hf1_ge h12; omega) (by clear * - hf3_ge hrb3; omega)
                (by clear * - hf3_ge hf13; omega) (by clear * - hodd' hf3_ge hf13; omega)
            · exact hcall (f2 - 1) f3 (f1 + 1) (d2 + 1) d3 (d1 - 1)
                (by clear * - hds hd1_pos; omega) (by clear * - hsum_f hf1 h12; omega)
                (by rw [show f2 - 1 + (d2 + 1) = f2 + d2 by omega,
                        show f1 + 1 + (d1 - 1) = f1 + d1 by omega, hms_swap23, hms_swap12]; exact hfms)
                (by clear * - hf1_ge h12; omega) (by clear * - hf3_ge hrb3; omega)
                (by clear * - hf3_ge h13' h12 h23; omega) (by clear * - hodd' hf1_ge h12 h12'; omega)

private lemma multiset_align_pairs :
    ∀ {k : ℕ} (f : Fin k → ℕ) (L : List (ℕ × ℕ)),
      (List.ofFn f : Multiset ℕ) = (L.map Prod.fst : Multiset ℕ) →
      ∃ g : Fin k → ℕ,
        (∑ i, g i) = (L.map Prod.snd).sum ∧
        (List.ofFn (fun i => f i + 2 * g i) : Multiset ℕ) =
          (L.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) := by
  intro k
  induction k with
  | zero =>
    intro f L h
    have hL0 : L.length = 0 := by
      have := congrArg Multiset.card h; simp at this; exact this.symm
    rcases List.eq_nil_of_length_eq_zero hL0 with rfl
    exact ⟨Fin.elim0, by simp, by simp⟩
  | succ k ih =>
    intro f L h
    have hmem : f 0 ∈ (L.map Prod.fst : Multiset ℕ) := by
      rw [← h]; exact Multiset.mem_coe.mpr (by rw [List.ofFn_succ]; simp)
    rcases List.mem_map.mp (Multiset.mem_coe.mp hmem) with ⟨u, hu, hu1⟩
    rcases List.mem_iff_getElem.mp hu with ⟨idx, hidx, hget⟩
    let L' := L.take idx ++ L.drop (idx + 1)
    have hL_sp : L = L.take idx ++ u :: L.drop (idx + 1) := by
      have := List.take_append_drop idx L
      rw [List.drop_eq_getElem_cons hidx, hget] at this; exact this.symm
    have htail : (List.ofFn (fun i : Fin k => f i.succ) : Multiset ℕ) = (L'.map Prod.fst : Multiset ℕ) := by
      have h1 : (f 0) ::ₘ (List.ofFn (fun i : Fin k => f i.succ) : Multiset ℕ) =
          (f 0) ::ₘ (L'.map Prod.fst : Multiset ℕ) := by
        have hL' : (L.map Prod.fst : Multiset ℕ) = (f 0) ::ₘ (L'.map Prod.fst : Multiset ℕ) := by
          conv_lhs => rw [hL_sp]
          simp only [L', List.map_append, List.map_cons, multiset_coe_append_eq, multiset_coe_cons_eq, hu1]
          apply Multiset.ext.mpr; intro m; simp only [Multiset.count_add, Multiset.count_cons]; omega
        rw [← hL', ← h, List.ofFn_succ]; rfl
      exact multiset_cons_inj_right (f 0) h1
    rcases ih (fun i : Fin k => f i.succ) L' htail with ⟨g', hsum', hms'⟩
    refine ⟨Fin.cons u.2 g', ?_, ?_⟩
    · rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, hsum']
      conv_rhs => rw [hL_sp]
      simp only [L', List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
    · rw [List.ofFn_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      change (f 0 + 2 * u.2) ::ₘ (List.ofFn (fun i : Fin k => f i.succ + 2 * g' i) : Multiset ℕ) = _
      rw [hms', ← hu1]
      conv_rhs => rw [hL_sp]
      simp only [L', List.map_append, List.map_cons, multiset_coe_append_eq, multiset_coe_cons_eq]
      apply Multiset.ext.mpr; intro m; simp only [Multiset.count_add, Multiset.count_cons]; omega

private lemma peel_s2b {d s c1 : ℕ} {b : Multiset ℕ}
    (hb_pos : ∀ x ∈ b, 0 < x) (hb1 : 1 ∈ b) (hb_sum : b.sum = d)
    (hcard : 2 * s + 2 * b.card + c1 + 2 = d) (hs1 : 1 ≤ s) (hc1 : 1 ≤ c1)
    (h2ge3 : 2 ≤ (b.filter (3 ≤ ·)).card) :
    ∃ (W0 W1 : ℕ × ℕ) (rem : List (ℕ × ℕ)),
      3 ≤ W0.1 ∧ 3 ≤ W1.1 ∧ (∀ p ∈ rem, 1 ≤ p.1) ∧
      W0.2 + W1.2 + (rem.map Prod.snd).sum = s ∧
      ({W0.1 + 2 * W0.2, W1.1 + 2 * W1.2} : Multiset ℕ) +
        (rem.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) = b ∧
      1 ≤ (rem.filter (fun p => decide (p.1 = 1 ∧ p.2 = 0))).length ∧
      (let eb_sh := (W0.1 - 3) + (W1.1 - 3)
       let lp_fr := W0.2 + W1.2
       (eb_sh = 0 ∧ lp_fr = 0 → ∃ p ∈ rem, p.1 = 1 ∧ 1 ≤ p.2) ∧
       (1 ≤ eb_sh + lp_fr → ∀ p ∈ rem, 2 ≤ p.1 →
         (p.1 - 2) + p.2 ≤ eb_sh + lp_fr + 1 ∧
         (p.1 - 2) + p.2 ≤ 2 * eb_sh + lp_fr ∧
         2 * (p.1 - 2) + p.2 ≤ 2 * eb_sh + lp_fr + 1) ∧
       ((∃ p ∈ rem, p.1 = 1 ∧ 1 ≤ p.2) →
         W0.1 ≤ 4 ∧ W1.1 ≤ 4 ∧ (∀ q ∈ rem, q.1 ≤ 3) ∧
         (∀ p ∈ rem, p.1 = 1 → 1 ≤ p.2 →
           p.2 ≤ W0.2 + 1 ∧ p.2 ≤ W1.2 + 1 ∧
           (2 ≤ p.2 → ∀ q ∈ rem, q.1 = 3 → 1 ≤ q.2)) ∧
         (∀ q ∈ rem, q.1 = 3 → q.2 ≤ W0.2 ∧ q.2 ≤ W1.2) ∧
         (∀ q ∈ rem, q.1 = 2 →
           q.2 ≤ W0.2 + (if W0.1 = 4 then 1 else 0) ∧
           q.2 ≤ W1.2 + (if W1.1 = 4 then 1 else 0)))) := by
  let L := (b.sort (· ≤ ·)).reverse
  have hL_coe : (L : Multiset ℕ) = b := by
    simp only [L, Multiset.coe_reverse]; exact b.sort_eq (· ≤ ·)
  have hL_pw : L.Pairwise (· ≥ ·) := by
    simpa [L] using (Multiset.pairwise_sort b (· ≤ ·)).reverse
  have hL_len : 2 ≤ L.length := by
    have h1 := Multiset.card_le_card (Multiset.filter_le (3 ≤ ·) b)
    have h2 : b.card = L.length := by rw [← hL_coe, Multiset.coe_card]
    omega
  rcases L with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
  · simp at hL_len
  · simp at hL_len
  have hpw0 : ∀ x ∈ b1 :: rest, x ≤ b0 := (List.pairwise_cons.mp hL_pw).1
  have hpw1 : ∀ x ∈ rest, x ≤ b1 := (List.pairwise_cons.mp (List.pairwise_cons.mp hL_pw).2).1
  have hb01 : b1 ≤ b0 := hpw0 b1 (by simp)
  have hb1_3 : 3 ≤ b1 := by
    by_contra hlt
    have hcnt : ((b0 :: b1 :: rest : List ℕ).filter (fun x => decide (3 ≤ x))).length ≤ 1 := by
      have hrest : ∀ x ∈ rest, ¬ (3 ≤ x) := fun x hx => by have := hpw1 x hx; omega
      have hrf : rest.filter (fun x => decide (3 ≤ x)) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by simp [hrest x hx])
      simp only [List.filter_cons, hrf, decide_eq_true_eq]; split_ifs <;> simp
    have heq : (b.filter (3 ≤ ·)).card =
        ((b0 :: b1 :: rest : List ℕ).filter (fun x => decide (3 ≤ x))).length := by
      rw [← hL_coe]; simp [Multiset.filter_coe]
    omega
  have hrest_pos : ∀ x ∈ rest, 1 ≤ x := fun x hx =>
    hb_pos x (by rw [← hL_coe]; exact Multiset.mem_coe.mpr (by simp [hx]))
  have hrest_1 : 1 ∈ rest := by
    have hmem : 1 ∈ (b0 :: b1 :: rest : List ℕ) := Multiset.mem_coe.mp (by rw [hL_coe]; exact hb1)
    simp only [List.mem_cons] at hmem
    rcases hmem with h | h | h
    · omega
    · omega
    · exact h
  let Inv (k : ℕ) (W0 W1 : ℕ × ℕ) (rem : List (ℕ × ℕ)) : Prop :=
    3 ≤ W0.1 ∧ 3 ≤ W1.1 ∧ (∀ p ∈ rem, 1 ≤ p.1) ∧
    W0.2 + W1.2 + (rem.map Prod.snd).sum = k ∧
    ({W0.1 + 2 * W0.2, W1.1 + 2 * W1.2} : Multiset ℕ) +
      (rem.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) = b ∧
    1 ≤ (rem.filter (fun p => decide (p.1 = 1 ∧ p.2 = 0))).length ∧
    (∀ p ∈ rem, p.1 + 2 * p.2 ≤ W0.1 + 2 * W0.2 ∧ p.1 + 2 * p.2 ≤ W1.1 + 2 * W1.2) ∧
    (∀ p ∈ rem, p.1 ≤ W0.1 + (if W0.2 = 0 then 0 else 1) ∧
                p.1 ≤ W1.1 + (if W1.2 = 0 then 0 else 1)) ∧
    ((∃ p ∈ rem, p.1 = 1 ∧ 1 ≤ p.2) →
      W0.1 ≤ 4 ∧ W1.1 ≤ 4 ∧ (∀ q ∈ rem, q.1 ≤ 3) ∧
      (∀ p ∈ rem, p.1 = 1 → 1 ≤ p.2 → 2 ≤ p.2 → ∀ q ∈ rem, q.1 = 3 → 1 ≤ q.2))
  have hstep : ∀ k ≤ s, ∃ W0 W1 rem, Inv k W0 W1 rem := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨(b0, 0), (b1, 0), rest.map (fun x => (x, 0)),
        by omega, hb1_3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p hp; rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩; exact hrest_pos x hx
      · simp only [zero_add, List.map_map]
        change (rest.map (fun _ => 0)).sum = 0; simp
      · have hmap : (rest.map (fun x => (x, 0))).map (fun p => p.1 + 2 * p.2) = rest := by
          rw [List.map_map]; change rest.map (fun x => x) = rest; simp
        rw [hmap, ← hL_coe]; simp [Multiset.insert_eq_cons]
      · have hmem : (1, 0) ∈ (rest.map (fun x => (x, 0))).filter (fun p => decide (p.1 = 1 ∧ p.2 = 0)) := by
          rw [List.mem_filter]; exact ⟨List.mem_map.mpr ⟨1, hrest_1, rfl⟩, by decide⟩
        exact List.length_pos_of_mem hmem
      · intro p hp; rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        exact ⟨by have := hpw0 x (by simp [hx]); omega, by have := hpw1 x hx; omega⟩
      · intro p hp; rcases List.mem_map.mp hp with ⟨x, hx, rfl⟩
        exact ⟨by simp; have := hpw0 x (by simp [hx]); omega, by simp; have := hpw1 x hx; omega⟩
      · rintro ⟨p, hp, _, h2⟩; rcases List.mem_map.mp hp with ⟨_, _, rfl⟩; simp at h2
    | succ k ih =>
      intro hks
      rcases ih (by omega) with ⟨W0, W1, rem, hW0_3, hW1_3, hrem_pos, hsum_lp, hms_b,
        h10, hinv2, hinv1, hinv_out⟩
      have hupd_rem : ∀ (idx : ℕ) (hidx : idx < rem.length),
          3 ≤ (rem[idx]'hidx).1 →
          let p0 := rem[idx]'hidx
          let rem' := rem.set idx (p0.1 - 2, p0.2 + 1)
          (∀ p ∈ rem', 1 ≤ p.1) ∧
          W0.2 + W1.2 + (rem'.map Prod.snd).sum = k + 1 ∧
          ({W0.1 + 2 * W0.2, W1.1 + 2 * W1.2} : Multiset ℕ) +
            (rem'.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) = b ∧
          1 ≤ (rem'.filter (fun p => decide (p.1 = 1 ∧ p.2 = 0))).length ∧
          (∀ p ∈ rem', p.1 + 2 * p.2 ≤ W0.1 + 2 * W0.2 ∧ p.1 + 2 * p.2 ≤ W1.1 + 2 * W1.2) ∧
          (∀ p ∈ rem', p.1 ≤ W0.1 + (if W0.2 = 0 then 0 else 1) ∧
                      p.1 ≤ W1.1 + (if W1.2 = 0 then 0 else 1)) := by
        intro idx hidx hp3
        set p0 := rem[idx]'hidx
        set rem' := rem.set idx (p0.1 - 2, p0.2 + 1)
        have hsplit : rem = rem.take idx ++ p0 :: rem.drop (idx + 1) := by
          have := List.take_append_drop idx rem
          rw [List.drop_eq_getElem_cons hidx] at this; exact this.symm
        have hsplit' : rem' = rem.take idx ++ (p0.1 - 2, p0.2 + 1) :: rem.drop (idx + 1) := by
          simp only [rem', list_set_split hidx]
        have hmem_rem' : ∀ p ∈ rem', p = (p0.1 - 2, p0.2 + 1) ∨ p ∈ rem := by
          intro p hp; rw [hsplit'] at hp
          simp only [List.mem_append, List.mem_cons] at hp
          rcases hp with h | h | h
          · exact Or.inr (List.mem_of_mem_take h)
          · exact Or.inl h
          · exact Or.inr (List.mem_of_mem_drop h)
        have hp0_mem : p0 ∈ rem := List.getElem_mem hidx
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro p hp; rcases hmem_rem' p hp with rfl | h
          · simp; omega
          · exact hrem_pos p h
        · have hs1 : (rem.map Prod.snd).sum =
              ((rem.take idx).map Prod.snd).sum + p0.2 + ((rem.drop (idx + 1)).map Prod.snd).sum := by
            conv_lhs => rw [hsplit]
            simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
          have hs2 : (rem'.map Prod.snd).sum =
              ((rem.take idx).map Prod.snd).sum + (p0.2 + 1) + ((rem.drop (idx + 1)).map Prod.snd).sum := by
            rw [hsplit']; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
          dsimp only [rem'] at hs2; omega
        · have hm : rem'.map (fun p => p.1 + 2 * p.2) = rem.map (fun p => p.1 + 2 * p.2) := by
            conv_lhs => rw [hsplit']
            conv_rhs => rw [hsplit]
            simp only [List.map_append, List.map_cons]
            congr 1; congr 1; omega
          rw [hm]; exact hms_b
        · have hf : (rem'.filter (fun p => decide (p.1 = 1 ∧ p.2 = 0))).length =
              (rem.filter (fun p => decide (p.1 = 1 ∧ p.2 = 0))).length := by
            conv_lhs => rw [hsplit']
            conv_rhs => rw [hsplit]
            simp only [List.filter_append, List.filter_cons, List.length_append]
            have h1 : decide (p0.1 = 1 ∧ p0.2 = 0) = false := by rw [decide_eq_false_iff_not]; omega
            have h2 : decide (p0.1 - 2 = 1 ∧ p0.2 + 1 = 0) = false := by rw [decide_eq_false_iff_not]; omega
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
          dsimp only [rem'] at hf; omega
        · intro p hp; rcases hmem_rem' p hp with rfl | h
          · have h2 := hinv2 p0 hp0_mem; simp; omega
          · exact hinv2 p h
        · intro p hp; rcases hmem_rem' p hp with rfl | h
          · have h1 := hinv1 p0 hp0_mem; simp; omega
          · exact hinv1 p h
      let mx := max (max W0.1 W1.1) ((rem.map Prod.fst).foldr max 0)
      have hfold_ge : ∀ p ∈ rem, p.1 ≤ (rem.map Prod.fst).foldr max 0 := by
        have haux : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ≤ l.foldr max 0 := by
          intro l x hx
          induction l with
          | nil => simp at hx
          | cons a tl iht =>
            rcases List.mem_cons.mp hx with rfl | htl
            · simp
            · simp only [List.foldr_cons]; exact le_trans (iht htl) (le_max_right _ _)
        exact fun p hp => haux (rem.map Prod.fst) p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
      have hmx_ge_rem : ∀ p ∈ rem, p.1 ≤ mx := fun p hp => le_trans (hfold_ge p hp) (le_max_right _ _)
      by_cases hmx5 : 5 ≤ mx
      · by_cases hrem_mx : ∃ p ∈ rem, p.1 = mx
        · rcases List.mem_iff_getElem.mp hrem_mx.choose_spec.1 with ⟨idx, hidx, hget⟩
          have hp_eq : (rem[idx]'hidx).1 = mx := by rw [hget]; exact hrem_mx.choose_spec.2
          have hu := hupd_rem idx hidx (by omega)
          refine ⟨W0, W1, rem.set idx ((rem[idx]'hidx).1 - 2, (rem[idx]'hidx).2 + 1),
            hW0_3, hW1_3, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2, ?_⟩
          rintro ⟨q, hq, hq1, hq2⟩
          have hq_old : q ∈ rem := by
            have hsplit' := list_set_split (l := rem)
              (a := ((rem[idx]'hidx).1 - 2, (rem[idx]'hidx).2 + 1)) hidx
            rw [hsplit'] at hq; simp only [List.mem_append, List.mem_cons] at hq
            rcases hq with h | h | h
            · exact List.mem_of_mem_take h
            · rw [h] at hq1; simp at hq1; omega
            · exact List.mem_of_mem_drop h
          have ho := hinv_out ⟨q, hq_old, hq1, hq2⟩
          have := ho.2.2.1 (rem[idx]'hidx) (List.getElem_mem hidx); omega
        · push Not at hrem_mx
          have hrem_lt : ∀ p ∈ rem, p.1 ≤ mx - 1 := fun p hp => by
            have h1 := hmx_ge_rem p hp; have h2 := hrem_mx p hp; omega
          have hW_mx : W0.1 = mx ∨ W1.1 = mx := by
            have hfold_ex : (rem.map Prod.fst).foldr max 0 = 0 ∨
                ∃ p ∈ rem, p.1 = (rem.map Prod.fst).foldr max 0 := by
              clear * -
              induction rem with
              | nil => left; rfl
              | cons a tl iht =>
                simp only [List.map_cons, List.foldr_cons]
                rcases iht with h0 | ⟨q, hq, hqeq⟩
                · rw [h0]; right; exact ⟨a, by simp, by simp⟩
                · by_cases hle : a.1 ≤ (tl.map Prod.fst).foldr max 0
                  · right; exact ⟨q, List.mem_cons_of_mem _ hq, by omega⟩
                  · right; exact ⟨a, by simp, by omega⟩
            rcases hfold_ex with h0 | ⟨p, hp, hpeq⟩
            · dsimp only [mx] at hmx5 ⊢; rw [h0] at hmx5 ⊢; omega
            · have := hrem_lt p hp; dsimp only [mx] at hmx5 ⊢; omega
          rcases hW_mx with hW0_mx | hW1_mx
          · refine ⟨(W0.1 - 2, W0.2 + 1), W1, rem, by omega, hW1_3, hrem_pos,
              by simp; omega, ?_, h10, ?_, ?_, ?_⟩
            · simp only [show W0.1 - 2 + 2 * (W0.2 + 1) = W0.1 + 2 * W0.2 by omega]; exact hms_b
            · intro p hp; have := hinv2 p hp; simp; omega
            · intro p hp; have h1 := hinv1 p hp; have hlt := hrem_lt p hp; simp; omega
            · intro hex; have ho := hinv_out hex; omega
          · refine ⟨W0, (W1.1 - 2, W1.2 + 1), rem, hW0_3, by omega, hrem_pos,
              by simp; omega, ?_, h10, ?_, ?_, ?_⟩
            · simp only [show W1.1 - 2 + 2 * (W1.2 + 1) = W1.1 + 2 * W1.2 by omega]; exact hms_b
            · intro p hp; have := hinv2 p hp; simp; omega
            · intro p hp; have h1 := hinv1 p hp; have hlt := hrem_lt p hp; simp; omega
            · intro hex; have ho := hinv_out hex; omega
      · have hW0_4 : W0.1 ≤ 4 := by dsimp only [mx] at hmx5; omega
        have hW1_4 : W1.1 ≤ 4 := by dsimp only [mx] at hmx5; omega
        have hrem_4 : ∀ p ∈ rem, p.1 ≤ 4 := fun p hp => by have := hmx_ge_rem p hp; omega
        by_cases hrem4 : ∃ p ∈ rem, p.1 = 4
        · rcases List.mem_iff_getElem.mp hrem4.choose_spec.1 with ⟨idx, hidx, hget⟩
          have hp4 : (rem[idx]'hidx).1 = 4 := by rw [hget]; exact hrem4.choose_spec.2
          have hu := hupd_rem idx hidx (by omega)
          refine ⟨W0, W1, rem.set idx ((rem[idx]'hidx).1 - 2, (rem[idx]'hidx).2 + 1),
            hW0_3, hW1_3, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2, ?_⟩
          rintro ⟨q, hq, hq1, hq2⟩
          have hq_old : q ∈ rem := by
            have hsplit' := list_set_split (l := rem)
              (a := ((rem[idx]'hidx).1 - 2, (rem[idx]'hidx).2 + 1)) hidx
            rw [hsplit'] at hq; simp only [List.mem_append, List.mem_cons] at hq
            rcases hq with h | h | h
            · exact List.mem_of_mem_take h
            · rw [h] at hq1; simp at hq1; omega
            · exact List.mem_of_mem_drop h
          have ho := hinv_out ⟨q, hq_old, hq1, hq2⟩
          have := ho.2.2.1 (rem[idx]'hidx) (List.getElem_mem hidx); omega
        · push Not at hrem4
          have hrem_3 : ∀ p ∈ rem, p.1 ≤ 3 := fun p hp => by
            have := hrem_4 p hp; have := hrem4 p hp; omega
          have hex3 : ∃ p ∈ rem, p.1 = 3 := by
            by_contra hall; push Not at hall
            have hrem_2 : ∀ p ∈ rem, p.1 ≤ 2 := fun p hp => by
              have := hrem_3 p hp; have := hall p hp; omega
            have hsum_rem : (rem.map Prod.fst).sum + 1 ≤ 2 * rem.length := by
              have h1mem : ∃ q ∈ rem, q.1 = 1 ∧ q.2 = 0 := by
                have hne : rem.filter (fun p => decide (p.1 = 1 ∧ p.2 = 0)) ≠ [] :=
                  List.ne_nil_of_length_pos (by omega)
                rcases List.exists_mem_of_ne_nil _ hne with ⟨q, hq⟩
                rw [List.mem_filter] at hq; exact ⟨q, hq.1, by simpa using hq.2⟩
              rcases h1mem with ⟨q0, hq0, hq01, _⟩
              rcases List.mem_iff_getElem.mp hq0 with ⟨j0, hj0, hget0⟩
              have hsp : rem = rem.take j0 ++ q0 :: rem.drop (j0 + 1) := by
                have := List.take_append_drop j0 rem
                rw [List.drop_eq_getElem_cons hj0, hget0] at this; exact this.symm
              have hle_sum : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, p.1 ≤ 2) → (l.map Prod.fst).sum ≤ 2 * l.length := by
                intro l hl; induction l with
                | nil => simp
                | cons a tl iht =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons]
                  have ha := hl a (by simp)
                  have htl := iht (fun p hp => hl p (List.mem_cons_of_mem _ hp)); omega
              have h1 := hle_sum (rem.take j0) (fun p hp => hrem_2 p (List.mem_of_mem_take hp))
              have h2 := hle_sum (rem.drop (j0 + 1)) (fun p hp => hrem_2 p (List.mem_of_mem_drop hp))
              have hlen_sp : rem.length = (rem.take j0).length + 1 + (rem.drop (j0 + 1)).length := by
                conv_lhs => rw [hsp]
                simp; omega
              have hsum_sp : (rem.map Prod.fst).sum =
                  ((rem.take j0).map Prod.fst).sum + q0.1 + ((rem.drop (j0 + 1)).map Prod.fst).sum := by
                conv_lhs => rw [hsp]
                simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
              omega
            have hb_card_eq : b.card = 2 + rem.length := by
              have := congrArg Multiset.card hms_b
              simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons,
                Multiset.card_singleton, Multiset.coe_card, List.length_map] at this; omega
            have hb_sum_eq : b.sum = W0.1 + W1.1 + (rem.map Prod.fst).sum + 2 * k := by
              have h1 := congrArg Multiset.sum hms_b
              have hmap_sum : (rem.map (fun p => p.1 + 2 * p.2)).sum =
                  (rem.map Prod.fst).sum + 2 * (rem.map Prod.snd).sum := by
                clear * -; induction rem with
                | nil => simp
                | cons a tl iht => simp only [List.map_cons, List.sum_cons]; omega
              simp only [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons,
                Multiset.sum_singleton, Multiset.sum_coe, hmap_sum] at h1; omega
            omega
          by_cases h30 : ∃ p ∈ rem, p.1 = 3 ∧ p.2 = 0
          · rcases List.mem_iff_getElem.mp h30.choose_spec.1 with ⟨idx, hidx, hget⟩
            have hp30 : (rem[idx]'hidx).1 = 3 ∧ (rem[idx]'hidx).2 = 0 := by
              rw [hget]; exact h30.choose_spec.2
            have hu := hupd_rem idx hidx (by omega)
            refine ⟨W0, W1, rem.set idx ((rem[idx]'hidx).1 - 2, (rem[idx]'hidx).2 + 1),
              hW0_3, hW1_3, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2, ?_⟩
            intro _
            have hrem'_3 : ∀ q ∈ rem.set idx ((rem[idx]'hidx).1 - 2, (rem[idx]'hidx).2 + 1), q.1 ≤ 3 := by
              intro q hq
              have hsp := list_set_split (l := rem)
                (a := ((rem[idx]'hidx).1 - 2, (rem[idx]'hidx).2 + 1)) hidx
              rw [hsp] at hq; simp only [List.mem_append, List.mem_cons] at hq
              rcases hq with h | h | h
              · exact hrem_3 q (List.mem_of_mem_take h)
              · rw [h]; simp; omega
              · exact hrem_3 q (List.mem_of_mem_drop h)
            refine ⟨hW0_4, hW1_4, hrem'_3, ?_⟩
            intro p hp hp1 hp2 hp22 q hq hq3
            have hp_old : p ∈ rem := by
              have hsp := list_set_split (l := rem)
                (a := ((rem[idx]'hidx).1 - 2, (rem[idx]'hidx).2 + 1)) hidx
              rw [hsp] at hp; simp only [List.mem_append, List.mem_cons] at hp
              rcases hp with h | h | h
              · exact List.mem_of_mem_take h
              · rw [h] at hp22; simp at hp22; omega
              · exact List.mem_of_mem_drop h
            have hq_old : q ∈ rem := by
              have hsp := list_set_split (l := rem)
                (a := ((rem[idx]'hidx).1 - 2, (rem[idx]'hidx).2 + 1)) hidx
              rw [hsp] at hq; simp only [List.mem_append, List.mem_cons] at hq
              rcases hq with h | h | h
              · exact List.mem_of_mem_take h
              · rw [h] at hq3; simp at hq3; omega
              · exact List.mem_of_mem_drop h
            exact (hinv_out ⟨p, hp_old, hp1, hp2⟩).2.2.2 p hp_old hp1 hp2 hp22 q hq_old hq3
          · push Not at h30
            rcases List.mem_iff_getElem.mp hex3.choose_spec.1 with ⟨idx, hidx, hget⟩
            have hp3 : (rem[idx]'hidx).1 = 3 := by rw [hget]; exact hex3.choose_spec.2
            have hu := hupd_rem idx hidx (by omega)
            refine ⟨W0, W1, rem.set idx ((rem[idx]'hidx).1 - 2, (rem[idx]'hidx).2 + 1),
              hW0_3, hW1_3, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2.1, hu.2.2.2.2.2, ?_⟩
            intro _
            have hrem'_3 : ∀ q ∈ rem.set idx ((rem[idx]'hidx).1 - 2, (rem[idx]'hidx).2 + 1), q.1 ≤ 3 := by
              intro q hq
              have hsp := list_set_split (l := rem)
                (a := ((rem[idx]'hidx).1 - 2, (rem[idx]'hidx).2 + 1)) hidx
              rw [hsp] at hq; simp only [List.mem_append, List.mem_cons] at hq
              rcases hq with h | h | h
              · exact hrem_3 q (List.mem_of_mem_take h)
              · rw [h]; simp; omega
              · exact hrem_3 q (List.mem_of_mem_drop h)
            refine ⟨hW0_4, hW1_4, hrem'_3, ?_⟩
            intro _ _ _ _ _ q hq hq3
            have hq_old : q ∈ rem := by
              have hsp := list_set_split (l := rem)
                (a := ((rem[idx]'hidx).1 - 2, (rem[idx]'hidx).2 + 1)) hidx
              rw [hsp] at hq; simp only [List.mem_append, List.mem_cons] at hq
              rcases hq with h | h | h
              · exact List.mem_of_mem_take h
              · rw [h] at hq3; simp at hq3; omega
              · exact List.mem_of_mem_drop h
            have hne0 := h30 q hq_old hq3; omega
  rcases hstep s le_rfl with ⟨W0, W1, rem, hW0_3, hW1_3, hrem_pos, hsum_lp, hms_b,
    h10, hinv2, hinv1, hinv_out⟩
  by_cases hsw : W0 = (3, 1) ∧ W1 = (3, 1) ∧ (4, 0) ∈ rem
  · rcases hsw with ⟨rfl, rfl, h40⟩
    rcases List.mem_iff_getElem.mp h40 with ⟨idx, hidx, hget⟩
    let rem' := rem.set idx (3, 1)
    have hsp : rem = rem.take idx ++ (4, 0) :: rem.drop (idx + 1) := by
      have := List.take_append_drop idx rem
      rw [List.drop_eq_getElem_cons hidx, hget] at this; exact this.symm
    have hsp' : rem' = rem.take idx ++ (3, 1) :: rem.drop (idx + 1) := by
      simp only [rem', list_set_split hidx]
    have hmem' : ∀ p ∈ rem', p = (3, 1) ∨ p ∈ rem := by
      intro p hp; rw [hsp'] at hp; simp only [List.mem_append, List.mem_cons] at hp
      rcases hp with h | h | h
      · exact Or.inr (List.mem_of_mem_take h)
      · exact Or.inl h
      · exact Or.inr (List.mem_of_mem_drop h)
    refine ⟨(4, 0), (3, 1), rem', by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; rcases hmem' p hp with rfl | h
      · omega
      · exact hrem_pos p h
    · have hs1 : (rem.map Prod.snd).sum =
          ((rem.take idx).map Prod.snd).sum + 0 + ((rem.drop (idx + 1)).map Prod.snd).sum := by
        conv_lhs => rw [hsp]
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
      have hs2 : (rem'.map Prod.snd).sum =
          ((rem.take idx).map Prod.snd).sum + 1 + ((rem.drop (idx + 1)).map Prod.snd).sum := by
        rw [hsp']; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
      simp at hsum_lp ⊢; omega
    · have hm : ({4 + 2 * 0, 3 + 2 * 1} : Multiset ℕ) + (rem'.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) =
          ({3 + 2 * 1, 3 + 2 * 1} : Multiset ℕ) + (rem.map (fun p => p.1 + 2 * p.2) : Multiset ℕ) := by
        conv_lhs => rw [hsp']
        conv_rhs => rw [hsp]
        simp only [List.map_append, List.map_cons, multiset_coe_append_eq, multiset_coe_cons_eq]
        apply Multiset.ext.mpr; intro m
        simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
      rw [hm]; exact hms_b
    · have hf : (rem'.filter (fun p => decide (p.1 = 1 ∧ p.2 = 0))).length =
          (rem.filter (fun p => decide (p.1 = 1 ∧ p.2 = 0))).length := by
        conv_lhs => rw [hsp']
        conv_rhs => rw [hsp]
        simp [List.filter_append, List.length_append]
      omega
    · intro h; simp at h
    · intro _ p hp hp2
      have hle5 : p.1 + 2 * p.2 ≤ 5 ∧ p.1 ≤ 4 := by
        rcases hmem' p hp with rfl | h
        · omega
        · have h2 := hinv2 p h; have h1 := hinv1 p h; simp at h1 h2; omega
      simp; omega
    · rintro ⟨q, hq, hq1, hq2⟩
      have hq_old : q ∈ rem := by
        rcases hmem' q hq with rfl | h
        · simp at hq1
        · exact h
      have ho := hinv_out ⟨q, hq_old, hq1, hq2⟩
      have := ho.2.2.1 (4, 0) h40; simp at this
  · refine ⟨W0, W1, rem, hW0_3, hW1_3, hrem_pos, hsum_lp, hms_b, h10, ?_, ?_, ?_⟩
    · rintro ⟨h0, h1⟩
      have hpos_rem : 1 ≤ (rem.map Prod.snd).sum := by omega
      have hex_p : ∃ p ∈ rem, 1 ≤ p.2 := by
        by_contra hall; push Not at hall
        have hz : (rem.map Prod.snd).sum = 0 := by
          clear * - hall; induction rem with
          | nil => simp
          | cons a tl iht =>
            have ha := hall a (by simp)
            have htl := iht (fun x hx => hall x (List.mem_cons_of_mem _ hx)); simp; omega
        omega
      rcases hex_p with ⟨p, hp, hp2⟩
      have hle := hinv2 p hp; have hp1 := hrem_pos p hp
      exact ⟨p, hp, by omega, hp2⟩
    · intro hpos p hp hp2
      have h1 := hinv1 p hp; have h2 := hinv2 p hp
      have hnot_ex : ¬ (W0.1 = 3 ∧ W0.2 = 1 ∧ W1.1 = 3 ∧ W1.2 = 1 ∧ p.1 = 4 ∧ p.2 = 0) := by
        rintro ⟨a, b', c', d', e', f'⟩
        have hp_eq : p = (4, 0) := Prod.ext e' f'
        exact hsw ⟨Prod.ext a b', Prod.ext c' d', hp_eq ▸ hp⟩
      clear * - hW0_3 hW1_3 hpos hp2 h1 h2 hnot_ex
      split_ifs at h1 <;> omega
    · intro hex
      rcases hinv_out hex with ⟨hW0_4, hW1_4, hrem3, h2ge⟩
      refine ⟨hW0_4, hW1_4, hrem3, ?_, ?_, ?_⟩
      · intro p hp hp1 hp2
        have h2 := hinv2 p hp
        exact ⟨by omega, by omega, h2ge p hp hp1 hp2⟩
      · intro q hq hq3; have h2 := hinv2 q hq; omega
      · intro q hq hq2; have h2 := hinv2 q hq; split_ifs <;> omega

private lemma thetaWW_realize_2B1 {d p q t s c1 c2 : ℕ} {b : Multiset ℕ}
    (hp2 : 2 ≤ p) (hq3 : 3 ≤ q) (_hqt : q ≤ t) (_hs1 : 1 ≤ s) (hc1 : 1 ≤ c1)
    (hdA : p + q + t + s = d) (hdC : 2 * c2 + c1 = d)
    (hcard : 2 * s + 2 * b.card + c1 + 2 = d) (hb_sum_d : b.sum = d)
    (W0 W1 : ℕ × ℕ) (rem_ge2 rem_1 : List (ℕ × ℕ))
    (hW0 : 3 ≤ W0.1) (hW1 : 3 ≤ W1.1)
    (hge2 : ∀ u ∈ rem_ge2, 2 ≤ u.1) (h1 : ∀ u ∈ rem_1, u.1 = 1)
    (hM_le : p + q - 1 ≤ rem_ge2.length + 3)
    (hge3_ord : ∀ u ∈ rem_ge2.drop (p + q - 4), 3 ≤ u.1 → ∀ v ∈ rem_ge2.take (p + q - 4), 3 ≤ v.1)
    (hlp_tot : W0.2 + W1.2 + ((rem_ge2 ++ rem_1).map Prod.snd).sum = s)
    (hb_eq : ({W0.1 + 2 * W0.2, W1.1 + 2 * W1.2} : Multiset ℕ) +
      ((rem_ge2 ++ rem_1).map (fun u => u.1 + 2 * u.2) : Multiset ℕ) = b) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧
      fullCycleType z = Multiset.replicate c2 2 + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let e1 := p - 1; let e2 := 1; let e3 := q - 1; let M := p + q - 1
  have he1 : 1 ≤ e1 := by omega
  have he2 : 1 ≤ e2 := by omega
  have he3 : 1 ≤ e3 := by omega
  have hM4 : 4 ≤ M := by omega
  let base_oth := rem_ge2.take (M - 3)
  let b_out := rem_ge2.drop (M - 3) ++ rem_1
  have hbase_len : base_oth.length = M - 3 := by simp only [base_oth, List.length_take]; omega
  have hsplit_all : rem_ge2 ++ rem_1 = base_oth ++ b_out := by
    simp only [base_oth, b_out, ← List.append_assoc, List.take_append_drop]
  have hbase_ge2 : ∀ u ∈ base_oth, 2 ≤ u.1 := fun u hu => hge2 u (List.mem_of_mem_take hu)
  have hbout_pos : ∀ u ∈ b_out, 1 ≤ u.1 := by
    intro u hu; simp only [b_out, List.mem_append] at hu
    rcases hu with h | h
    · have := hge2 u (List.mem_of_mem_drop h); omega
    · have := h1 u h; omega
  have hb_card_eq : b.card = M - 1 + b_out.length := by
    have h1' := congrArg Multiset.card hb_eq
    rw [hsplit_all] at h1'
    simp only [Multiset.card_add, Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton,
      Multiset.coe_card, List.length_map, List.length_append, hbase_len] at h1'; omega
  have hb_sum_eq : b.sum = W0.1 + W1.1 + (base_oth.map Prod.fst).sum +
      (b_out.map Prod.fst).sum + 2 * s := by
    have h1' := congrArg Multiset.sum hb_eq
    rw [hsplit_all] at h1' hlp_tot
    have hms : ∀ (l : List (ℕ × ℕ)), (l.map (fun u => u.1 + 2 * u.2)).sum =
        (l.map Prod.fst).sum + 2 * (l.map Prod.snd).sum := by
      intro l; induction l with
      | nil => simp
      | cons a tl iht => simp only [List.map_cons, List.sum_cons]; omega
    simp only [Multiset.sum_add, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton,
      Multiset.sum_coe, hms, List.map_append, List.sum_append] at h1' hlp_tot ⊢
    omega
  let m := 2 * b_out.length + c1
  have hm_eq : e1 + e3 + m + s = t := by
    clear * - hp2 hq3 hdA hcard hb_card_eq; omega
  have hge2_sum : ∀ (l : List (ℕ × ℕ)), (∀ u ∈ l, 2 ≤ u.1) →
      (l.map (fun u => u.1 - 2)).sum + 2 * l.length = (l.map Prod.fst).sum := by
    intro l hl; induction l with
    | nil => simp
    | cons a tl iht =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hl a (by simp)
      have htl := iht (fun u hu => hl u (List.mem_cons_of_mem _ hu)); omega
  have heb_tot : (W0.1 - 3) + (W1.1 - 3) +
      (base_oth.map (fun u => u.1 - 2)).sum + (b_out.map Prod.fst).sum = m := by
    have hbo := hge2_sum base_oth hbase_ge2
    clear * - hW0 hW1 hbo hbase_len hb_sum_eq hb_sum_d hdA hcard hb_card_eq hp2 hq3; omega
  have hbase := thetaWW_facesState he1 he2 he3
  let nb0 := e1 + e2 + e3 - 1
  let nc0 := e1 + e2 + e3
  have hwt0 : ∀ i : Fin nb0, i.val < 2 ∨
      (i.val < 1 + e1 ∧ ((0 : Fin 3).val = 0 ∨ (0 : Fin 3).val = 1)) ∨
      (1 + e1 ≤ i.val ∧ i.val < e1 + e2 ∧ ((0 : Fin 3).val = 1 ∨ (0 : Fin 3).val = 2)) ∨
      (e1 + e2 ≤ i.val ∧ ((0 : Fin 3).val = 2 ∨ (0 : Fin 3).val = 0)) := by
    intro i
    by_cases h2 : i.val < 2
    · exact Or.inl h2
    · by_cases h1' : i.val < 1 + e1
      · exact Or.inr (Or.inl ⟨h1', Or.inl rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, Or.inr rfl⟩))
  let eb : Fin nb0 → ℕ := fun i =>
    if i.val = 0 then W0.1 - 3
    else if i.val = 1 then W1.1 - 3
    else (base_oth[i.val - 2]'(by omega)).1 - 2
  have heb_sum : ∑ i : Fin nb0, eb i =
      (W0.1 - 3) + (W1.1 - 3) + (base_oth.map (fun u => u.1 - 2)).sum := by
    rw [(list_ofFn_sum eb).symm]
    have hL : List.ofFn eb = (W0.1 - 3) :: (W1.1 - 3) :: base_oth.map (fun u => u.1 - 2) := by
      apply List.ext_getElem
      · simp [hbase_len]; omega
      · intro j hj1 hj2
        simp only [List.getElem_ofFn, eb]
        cases j with
        | zero => simp
        | succ j => cases j with | zero => simp | succ j => simp
    rw [hL]; simp; omega
  have hroot : 0 < m → 1 ≤ (∑ i : Fin nb0, eb i) + ∑ _ : Fin nc0, (0 : ℕ) := by
    intro _
    by_cases hex3 : ∃ u ∈ rem_ge2.drop (M - 3), 3 ≤ u.1
    · rcases hex3 with ⟨u, hu, hu3⟩
      have h0_lt : 0 < base_oth.length := by omega
      have hv3 : 3 ≤ (base_oth[0]'h0_lt).1 :=
        hge3_ord u (by rwa [show p + q - 4 = M - 3 by omega]) hu3 (base_oth[0]'h0_lt)
          (by rw [show p + q - 4 = M - 3 by omega]; exact List.getElem_mem h0_lt)
      have hmem_eb : (base_oth[0]'h0_lt).1 - 2 ∈ base_oth.map (fun u => u.1 - 2) :=
        List.mem_map.mpr ⟨base_oth[0]'h0_lt, List.getElem_mem h0_lt, rfl⟩
      have hge1 : 1 ≤ (base_oth.map (fun u => u.1 - 2)).sum :=
        le_trans (by omega) (List.le_sum_of_mem hmem_eb)
      rw [heb_sum]; simp; omega
    · push Not at hex3
      have hbout_le2 : ∀ u ∈ b_out, u.1 ≤ 2 := by
        intro u hu; simp only [b_out, List.mem_append] at hu
        rcases hu with h | h
        · have := hex3 u h; omega
        · have := h1 u h; omega
      have hsum_le : (b_out.map Prod.fst).sum ≤ 2 * b_out.length := by
        have hle : ∀ l : List (ℕ × ℕ), (∀ u ∈ l, u.1 ≤ 2) → (l.map Prod.fst).sum ≤ 2 * l.length := by
          intro l hl; induction l with
          | nil => simp
          | cons a tl iht =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have ha := hl a (by simp)
            have htl := iht (fun u hu => hl u (List.mem_cons_of_mem _ hu)); omega
        exact hle b_out hbout_le2
      rw [heb_sum]; simp; omega
  have hgrow := facesState_grow_forest_face m (0 : Fin 3) eb (fun _ => 0)
    (b_out.map Prod.fst : Multiset ℕ)
    (Multiset.replicate b_out.length 2 + Multiset.replicate c1 1)
    hbase (fun i _ => hwt0 i) (fun _ h => by omega)
    (by simp [m]; omega)
    (fun x hx => by rcases List.mem_map.mp (Multiset.mem_coe.mp hx) with ⟨u, hu, rfl⟩; exact hbout_pos u hu)
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with hy' | hy'
      · rw [(Multiset.mem_replicate.mp hy').2]; omega
      · rw [(Multiset.mem_replicate.mp hy').2]; omega)
    (by rw [heb_sum]; simpa using heb_tot)
    (by simp [m]; omega) hroot
  rcases hgrow with ⟨nb1, nc1, hnb1, hnc1, bw1, bc1, wTouch1, cTouch1, adj1,
    hbw1_pre, hbc1_pre, hbw1_ms, hbc1_ms, hwt1_pre, _, hwt1_new, _, _, hst1⟩
  have htail_b := tail_of_grow_pre hnb1 hbw1_pre hbw1_ms
  have hnb1_eq : nb1 = nb0 + b_out.length := by
    have := congrArg Multiset.card htail_b
    simp only [Multiset.coe_card, List.length_ofFn, List.length_map] at this; omega
  rcases multiset_align_pairs
      (fun i : Fin (nb1 - nb0) => bw1 ⟨nb0 + i.val, by omega⟩) b_out htail_b with
    ⟨g_out, hg_sum, hg_ms⟩
  -- Build loop matrix `lp : Fin nb1 → Fin 3 → ℕ` (all loops inside Face `0`!).
  let lp_v : Fin nb1 → ℕ := fun i =>
    if h0 : i.val = 0 then W0.2
    else if h1' : i.val = 1 then W1.2
    else if hlt : i.val < nb0 then (base_oth[i.val - 2]'(by omega)).2
    else g_out ⟨i.val - nb0, by omega⟩
  let lp : Fin nb1 → Fin 3 → ℕ := fun i t => if t = 0 then lp_v i else 0
  have hlp_wt : ∀ i t, 0 < lp i t → wTouch1 i t := by
    intro i t ht; dsimp only [lp] at ht; split_ifs at ht with ht0
    · subst ht0
      by_cases hlt : i.val < nb0
      · have hcast : i = Fin.castLE hnb1 ⟨i.val, hlt⟩ := Fin.ext rfl
        rw [hcast]; exact hwt1_pre ⟨i.val, hlt⟩ 0 (hwt0 ⟨i.val, hlt⟩)
      · exact hwt1_new i (by omega)
    · omega
  have hlp_row : ∀ i : Fin nb1, ∑ t : Fin 3, lp i t = lp_v i := fun i => by
    rw [Fin.sum_univ_three]; simp [lp]
  have hlp_tot_eq : ∑ i : Fin nb1, lp_v i = s := by
    rw [(list_ofFn_sum lp_v).symm]
    have hsp : List.ofFn lp_v =
        W0.2 :: W1.2 :: base_oth.map Prod.snd ++ List.ofFn g_out := by
      apply List.ext_getElem
      · simp [hbase_len]; omega
      · intro j hj1 hj2
        simp only [List.getElem_ofFn, lp_v]
        by_cases h0 : j = 0
        · subst h0; simp
        · by_cases h1' : j = 1
          · subst h1'; simp
          · by_cases hlt : j < nb0
            · have hlen1 : j < (W0.2 :: W1.2 :: base_oth.map Prod.snd).length := by
                simp [hbase_len]; omega
              rw [dif_neg h0, dif_neg h1', dif_pos hlt, List.getElem_append_left hlen1]
              cases j with | zero => omega | succ j => cases j with | zero => omega | succ j => simp
            · have hlen1 : (W0.2 :: W1.2 :: base_oth.map Prod.snd).length ≤ j := by
                simp [hbase_len]; omega
              rw [dif_neg h0, dif_neg h1', dif_neg hlt, List.getElem_append_right hlen1]
              simp only [List.getElem_ofFn]
              congr 1; apply Fin.ext; simp [hbase_len]; omega
    rw [hsp, List.sum_append, List.sum_cons, List.sum_cons, list_ofFn_sum, hg_sum]
    rw [hsplit_all, List.map_append, List.sum_append] at hlp_tot; omega
  have hlp_sum_all : ∑ i : Fin nb1, ∑ t : Fin 3, lp i t = s := by
    simp only [hlp_row]; exact hlp_tot_eq
  have hst2 := facesState_add_loop2_many hst1 lp hlp_wt
  have hd_final : 2 * (e1 + e2 + e3) + m + 2 * (∑ i, ∑ t, lp i t) = d := by
    rw [hlp_sum_all]; clear * - hp2 hq3 hdA hm_eq; omega
  rcases facesState_to_realizable (facesState_cast hd_final hst2) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hlp_sum_all, zero_add]
    have hF_eval : (List.ofFn (fun t : Fin 3 =>
        Function.update (![e1 + e3, e1 + e2, e2 + e3]) 0 ((![e1 + e3, e1 + e2, e2 + e3]) 0 + m) t +
          ∑ i : Fin nb1, lp i t) : Multiset ℕ) = {t, p, q} := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      have h1_fin : (Fin.succ 0 : Fin 3) = 1 := rfl
      have h2_fin : ((Fin.succ 0).succ : Fin 3) = 2 := rfl
      rw [h1_fin, h2_fin]
      have hs0 : ∑ i : Fin nb1, lp i 0 = s := by
        simpa [lp] using hlp_tot_eq
      have hs1' : ∑ i : Fin nb1, lp i 1 = 0 := Finset.sum_eq_zero (fun _ _ => by simp [lp])
      have hs2' : ∑ i : Fin nb1, lp i 2 = 0 := Finset.sum_eq_zero (fun _ _ => by simp [lp])
      simp only [Fin.isValue, Function.update_self, Matrix.cons_val_zero, hs0, hs1', hs2',
        Function.update_of_ne (show (1 : Fin 3) ≠ 0 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 0 by decide),
        Matrix.cons_val_one, Matrix.cons_val_two, add_zero]
      have h0 : e1 + e3 + m + s = t := hm_eq
      have h1' : e1 + e2 = p := by omega
      have h2' : e2 + e3 = q := by omega
      rw [h0, h1', h2']; rfl
    rw [hF_eval]; apply Multiset.ext.mpr; intro u
    simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
  · rw [hfy, add_zero]
    have hbw_final : (List.ofFn (fun i : Fin nb1 => bw1 i + 2 * ∑ t, lp i t) : Multiset ℕ) = b := by
      simp only [hlp_row]
      rw [ofFn_split_multiset hnb1 (fun i : Fin nb1 => bw1 i + 2 * lp_v i)]
      have hpre : (List.ofFn (fun i : Fin nb0 =>
          bw1 (Fin.castLE hnb1 i) + 2 * lp_v (Fin.castLE hnb1 i)) : Multiset ℕ) =
          ({W0.1 + 2 * W0.2, W1.1 + 2 * W1.2} : Multiset ℕ) +
            (base_oth.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) := by
        have hL : List.ofFn (fun i : Fin nb0 =>
            bw1 (Fin.castLE hnb1 i) + 2 * lp_v (Fin.castLE hnb1 i)) =
            (W0.1 + 2 * W0.2) :: (W1.1 + 2 * W1.2) :: base_oth.map (fun u => u.1 + 2 * u.2) := by
          apply List.ext_getElem
          · simp [hbase_len]; omega
          · intro j hj1 hj2
            simp only [List.getElem_ofFn, hbw1_pre]
            cases j with
            | zero => simp [eb, lp_v]; omega
            | succ j =>
              cases j with
              | zero => simp [eb, lp_v]; omega
              | succ j =>
                have hlt : j + 1 + 1 < nb0 := by simp [hbase_len] at hj2; omega
                dsimp only [eb, lp_v]
                simp only [Fin.val_castLE]
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
                  dif_neg (by omega), dif_neg (by omega), dif_pos hlt]
                have hge := hbase_ge2 (base_oth[j]'(by omega)) (List.getElem_mem (by omega))
                simp only [show j + 1 + 1 - 2 = j by omega, List.getElem_cons_succ, List.getElem_map]
                omega
        rw [hL]; simp [Multiset.insert_eq_cons]
      have hpost : (List.ofFn (fun i : Fin (nb1 - nb0) =>
          bw1 ⟨nb0 + i.val, by omega⟩ + 2 * lp_v ⟨nb0 + i.val, by omega⟩) : Multiset ℕ) =
          (b_out.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) := by
        have hfn : (fun i : Fin (nb1 - nb0) =>
            bw1 ⟨nb0 + i.val, by omega⟩ + 2 * lp_v ⟨nb0 + i.val, by omega⟩) =
            (fun i : Fin (nb1 - nb0) => bw1 ⟨nb0 + i.val, by omega⟩ + 2 * g_out i) := by
          funext i; dsimp only [lp_v]
          have h0 : nb0 + i.val ≠ 0 := by omega
          have h1' : nb0 + i.val ≠ 1 := by omega
          have hlt : ¬ (nb0 + i.val < nb0) := by omega
          rw [dif_neg h0, dif_neg h1', dif_neg hlt]
          congr 3; apply Fin.ext; simp
        rw [hfn]; exact hg_ms
      rw [hpre, hpost, ← hb_eq, hsplit_all]
      simp only [List.map_append, multiset_coe_append_eq]; abel
    exact hbw_final
  · rw [hfz, hlp_sum_all, add_zero, hbc1_ms]
    have hbc0 : (List.ofFn (fun j : Fin nc0 => (2 : ℕ) + 0) : Multiset ℕ) = Multiset.replicate nc0 2 := by
      simp [List.ofFn_const]; rfl
    rw [hbc0]
    have hc2_eq : nc0 + b_out.length + s = c2 := by
      clear * - hp2 hq3 hdA hdC hm_eq; omega
    apply Multiset.ext.mpr; intro u
    simp only [Multiset.count_add, Multiset.count_replicate]; split_ifs <;> omega

private lemma thetaWW_split3_vecs {e1 e2 e3 : ℕ} (w0 w1 D0 D1 D2 : ℕ)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (p1 : Fin (e1 - 1) → ℕ) (p3 : Fin (e3 - 1) → ℕ)
    (hsum : (∑ i, p1 i) + (∑ j, p3 j) + (w0 + w1) = D0 + D1 + D2)
    (h1 : ∑ i, p1 i ≤ D0 + D2) (h3 : ∑ j, p3 j ≤ D1 + D2) :
    (let nb0 := e1 + e2 + e3 - 1
    ∃ v_p v_q v_t : Fin nb0 → ℕ,
      ∑ i, v_p i = D0 ∧ ∑ i, v_q i = D1 ∧ ∑ i, v_t i = D2 ∧
      (∀ i : Fin nb0, 0 < v_p i → i.val < 1 + e1) ∧
      (∀ i : Fin nb0, 0 < v_q i → i.val < 2 ∨ e1 + e2 ≤ i.val) ∧
      (∀ i : Fin nb0, 0 < v_t i → i.val < 1 + e1 ∨ e1 + e2 ≤ i.val) ∧
      (∀ i : Fin nb0,
        v_p i + v_q i + v_t i =
          if h0 : i.val = 0 then w0
          else if h1 : i.val = 1 then w1
          else if h1' : i.val < 1 + e1 then p1 ⟨i.val - 2, by omega⟩
          else if h3' : e1 + e2 ≤ i.val then p3 ⟨i.val - (e1 + e2), by have := i.isLt; dsimp only [nb0] at this; omega⟩
          else 0)) := by
  let nb0 := e1 + e2 + e3 - 1
  rcases hall3_split (P1 := ∑ i, p1 i) (P2 := 0) (P3 := ∑ j, p3 j) (S0 := w0 + w1)
      (D0 := D0) (D1 := D1) (D2 := D2) (by omega) h1 (by omega) h3 with
    ⟨x10, x20, x31, s0, s1, s2, hx10, hx20, hx31, hs012, hD0, hD1, hD2⟩
  rcases split_excess_vec p1 x10 hx10 with ⟨p1_f0, p1_f2, hp1_sp, hp1_f0_sum⟩
  rcases split_excess_vec p3 x31 hx31 with ⟨p3_f1, p3_f2, hp3_sp, hp3_f1_sum⟩
  let w_vec : Fin 2 → ℕ := ![w0, w1]
  have hw_sum : ∑ i : Fin 2, w_vec i = w0 + w1 := by simp [w_vec]
  rcases split_excess_vec w_vec s0 (by rw [hw_sum]; omega) with ⟨w_f0, w_f12, hw_sp0, hw_f0_sum⟩
  have hw_f12_sum : ∑ i : Fin 2, w_f12 i = s1 + s2 := by
    have h1' := Finset.sum_add_distrib (f := w_f0) (g := w_f12) (s := Finset.univ)
    have h2' : ∑ i : Fin 2, (w_f0 i + w_f12 i) = ∑ i : Fin 2, w_vec i :=
      Finset.sum_congr rfl (fun i _ => hw_sp0 i)
    omega
  rcases split_excess_vec w_f12 s1 (by rw [hw_f12_sum]; omega) with ⟨w_f1, w_f2, hw_sp12, hw_f1_sum⟩
  have hw_f2_sum : ∑ i : Fin 2, w_f2 i = s2 := by
    have h1' := Finset.sum_add_distrib (f := w_f1) (g := w_f2) (s := Finset.univ)
    have h2' : ∑ i : Fin 2, (w_f1 i + w_f2 i) = ∑ i : Fin 2, w_f12 i :=
      Finset.sum_congr rfl (fun i _ => hw_sp12 i)
    omega
  let v_p : Fin nb0 → ℕ := fun i =>
    if h0 : i.val < 2 then w_f0 ⟨i.val, h0⟩
    else if h1' : i.val < 1 + e1 then p1_f0 ⟨i.val - 2, by omega⟩
    else 0
  let v_q : Fin nb0 → ℕ := fun i =>
    if h0 : i.val < 2 then w_f1 ⟨i.val, h0⟩
    else if h3' : e1 + e2 ≤ i.val then p3_f1 ⟨i.val - (e1 + e2), by have := i.isLt; dsimp only [nb0] at this; omega⟩
    else 0
  let v_t : Fin nb0 → ℕ := fun i =>
    if h0 : i.val < 2 then w_f2 ⟨i.val, h0⟩
    else if h1' : i.val < 1 + e1 then p1_f2 ⟨i.val - 2, by omega⟩
    else if h3' : e1 + e2 ≤ i.val then p3_f2 ⟨i.val - (e1 + e2), by have := i.isLt; dsimp only [nb0] at this; omega⟩
    else 0
  refine ⟨v_p, v_q, v_t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(list_ofFn_sum v_p).symm]
    have hL : List.ofFn v_p = List.ofFn w_f0 ++ List.ofFn p1_f0 ++ List.replicate (e2 + e3 - 2) 0 := by
      apply List.ext_getElem
      · simp [nb0]; omega
      · intro j hj1 hj2
        simp only [List.getElem_ofFn, v_p]
        by_cases h0 : j < 2
        · rw [dif_pos h0, List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]; simp only [List.getElem_ofFn]
        · by_cases h1' : j < 1 + e1
          · rw [dif_neg h0, dif_pos h1', List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]; simp
          · rw [dif_neg h0, dif_neg h1', List.getElem_append_right (by simp; omega)]; simp
    rw [hL, List.sum_append, List.sum_append, list_ofFn_sum, list_ofFn_sum, List.sum_replicate,
      smul_eq_mul, mul_zero, add_zero, hw_f0_sum, hp1_f0_sum]; omega
  · rw [(list_ofFn_sum v_q).symm]
    have hL : List.ofFn v_q = List.ofFn w_f1 ++ List.replicate (e1 + e2 - 2) 0 ++ List.ofFn p3_f1 := by
      apply List.ext_getElem
      · simp [nb0]; omega
      · intro j hj1 hj2
        simp only [List.getElem_ofFn, v_q]
        by_cases h0 : j < 2
        · rw [dif_pos h0, List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]; simp only [List.getElem_ofFn]
        · by_cases h3' : e1 + e2 ≤ j
          · rw [dif_neg h0, dif_pos h3', List.getElem_append_right (by simp; omega)]
            simp only [List.getElem_ofFn]; congr 1; apply Fin.ext; simp; omega
          · rw [dif_neg h0, dif_neg h3', List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by simp; omega)]; simp
    rw [hL, List.sum_append, List.sum_append, list_ofFn_sum, list_ofFn_sum, List.sum_replicate,
      smul_eq_mul, mul_zero, add_zero, hw_f1_sum, hp3_f1_sum]; omega
  · rw [(list_ofFn_sum v_t).symm]
    have hL : List.ofFn v_t =
        List.ofFn w_f2 ++ List.ofFn p1_f2 ++ List.replicate (e2 - 1) 0 ++ List.ofFn p3_f2 := by
      apply List.ext_getElem
      · simp [nb0]; omega
      · intro j hj1 hj2
        simp only [List.getElem_ofFn, v_t]
        by_cases h0 : j < 2
        · rw [dif_pos h0, List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
          simp only [List.getElem_ofFn]
        · by_cases h1' : j < 1 + e1
          · rw [dif_neg h0, dif_pos h1', List.getElem_append_left (by simp; omega),
                List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]; simp
          · by_cases h3' : e1 + e2 ≤ j
            · rw [dif_neg h0, dif_neg h1', dif_pos h3', List.getElem_append_right (by simp; omega)]
              simp only [List.getElem_ofFn]; congr 1; apply Fin.ext; simp; omega
            · rw [dif_neg h0, dif_neg h1', dif_neg h3', List.getElem_append_left (by simp; omega),
                  List.getElem_append_right (by simp; omega)]; simp
    have hp1_f2_sum : ∑ i, p1_f2 i = (∑ i, p1 i) - x10 := by
      have h1' := Finset.sum_add_distrib (f := p1_f0) (g := p1_f2) (s := Finset.univ)
      have h2' : ∑ i, (p1_f0 i + p1_f2 i) = ∑ i, p1 i := Finset.sum_congr rfl (fun i _ => hp1_sp i)
      omega
    have hp3_f2_sum : ∑ j, p3_f2 j = (∑ j, p3 j) - x31 := by
      have h1' := Finset.sum_add_distrib (f := p3_f1) (g := p3_f2) (s := Finset.univ)
      have h2' : ∑ j, (p3_f1 j + p3_f2 j) = ∑ j, p3 j := Finset.sum_congr rfl (fun j _ => hp3_sp j)
      omega
    rw [hL, List.sum_append, List.sum_append, List.sum_append, list_ofFn_sum, list_ofFn_sum,
      list_ofFn_sum, List.sum_replicate, smul_eq_mul, mul_zero, add_zero,
      hw_f2_sum, hp1_f2_sum, hp3_f2_sum]; omega
  · intro i hi; dsimp only [v_p] at hi; split_ifs at hi with h0 h1'
    · omega
    · exact h1'
    · omega
  · intro i hi; dsimp only [v_q] at hi; split_ifs at hi with h0 h3'
    · exact Or.inl h0
    · exact Or.inr h3'
    · omega
  · intro i hi; dsimp only [v_t] at hi; split_ifs at hi with h0 h1' h3'
    · left; omega
    · exact Or.inl h1'
    · exact Or.inr h3'
    · omega
  · intro i
    dsimp only [v_p, v_q, v_t]
    by_cases h0 : i.val = 0
    · have hlt2 : i.val < 2 := by omega
      have ha := hw_sp0 ⟨i.val, hlt2⟩; have hb := hw_sp12 ⟨i.val, hlt2⟩
      have hval0 : w_vec ⟨i.val, hlt2⟩ = w0 := by
        have : (⟨i.val, hlt2⟩ : Fin 2) = 0 := Fin.ext h0
        rw [this]; rfl
      rw [dif_pos h0, dif_pos hlt2, dif_pos hlt2, dif_pos hlt2]; omega
    · by_cases h1 : i.val = 1
      · have hlt2 : i.val < 2 := by omega
        have ha := hw_sp0 ⟨i.val, hlt2⟩; have hb := hw_sp12 ⟨i.val, hlt2⟩
        have hval1 : w_vec ⟨i.val, hlt2⟩ = w1 := by
          have : (⟨i.val, hlt2⟩ : Fin 2) = 1 := Fin.ext h1
          rw [this]; rfl
        rw [dif_neg h0, dif_pos h1, dif_pos hlt2, dif_pos hlt2, dif_pos hlt2]; omega
      · have hnot2 : ¬ (i.val < 2) := by omega
        rw [dif_neg h0, dif_neg h1, dif_neg hnot2, dif_neg hnot2, dif_neg hnot2]
        by_cases hp1 : i.val < 1 + e1
        · have hnot3 : ¬ (e1 + e2 ≤ i.val) := by omega
          rw [dif_pos hp1, dif_neg hnot3, dif_pos hp1, dif_pos hp1]
          have hsp := hp1_sp ⟨i.val - 2, by omega⟩; omega
        · by_cases hp3 : e1 + e2 ≤ i.val
          · rw [dif_neg hp1, dif_pos hp3, dif_neg hp1, dif_pos hp3, dif_neg hp1, dif_pos hp3]
            have hsp := hp3_sp ⟨i.val - (e1 + e2), by have := i.isLt; omega⟩; omega
          · rw [dif_neg hp1, dif_neg hp3, dif_neg hp1, dif_neg hp3, dif_neg hp1, dif_neg hp3]

private lemma facesState_replace_F {r d s nb nc : ℕ} {F F' : Fin r → ℕ}
    {bw : Fin nb → ℕ} {bc : Fin nc → ℕ}
    {wTouch : Fin nb → Fin r → Prop} {cTouch : Fin nc → Fin r → Prop}
    {adj : Fin nb → Fin nc → Prop} {b_ext c_ext : Multiset ℕ}
    (hF : F = F')
    (h : HasFacesState r d s nb nc F bw bc wTouch cTouch adj b_ext c_ext) :
    HasFacesState r d s nb nc F' bw bc wTouch cTouch adj b_ext c_ext :=
  hF ▸ h

private lemma vec3_upd0 (a b c k : ℕ) :
    Function.update ![a, b, c] (0 : Fin 3) (![a, b, c] 0 + k) = ![a + k, b, c] := by
  funext i; fin_cases i <;> rfl

private lemma vec3_upd1 (a b c k : ℕ) :
    Function.update ![a, b, c] (1 : Fin 3) (![a, b, c] 1 + k) = ![a, b + k, c] := by
  funext i; fin_cases i <;> rfl

private lemma vec3_upd2 (a b c k : ℕ) :
    Function.update ![a, b, c] (2 : Fin 3) (![a, b, c] 2 + k) = ![a, b, c + k] := by
  funext i; fin_cases i <;> rfl

private lemma thetaWW_bw_main_eq {e1 e2 e3 : ℕ}
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3)
    (W0 W1 : ℕ × ℕ) (hW0 : 3 ≤ W0.1) (hW1 : 3 ≤ W1.1)
    (p1_items p3_items : List (ℕ × ℕ))
    (hp1_len : p1_items.length = e1 - 1) (hp3_len : p3_items.length = e3 - 1)
    (hp1_ge2 : ∀ u ∈ p1_items, 2 ≤ u.1) (hp3_ge2 : ∀ u ∈ p3_items, 2 ≤ u.1)
    (bw_f lp_f eb_p eb_q eb_t lp_p lp_q lp_t : Fin (e1 + e2 + e3 - 1) → ℕ)
    (hbw_eq : ∀ j : Fin (e1 + e2 + e3 - 1),
      bw_f j = (if j.val < 2 then 3 else 2) + (eb_p j + eb_q j + eb_t j))
    (hlp_eq : ∀ j : Fin (e1 + e2 + e3 - 1), lp_f j = lp_p j + lp_q j + lp_t j)
    (heb_pt : ∀ i : Fin (e1 + e2 + e3 - 1),
      eb_p i + eb_q i + eb_t i =
        if h0 : i.val = 0 then W0.1 - 3
        else if h1 : i.val = 1 then W1.1 - 3
        else if hp1 : i.val < 1 + e1 then (p1_items[i.val - 2]'(by omega)).1 - 2
        else if hp3 : e1 + e2 ≤ i.val then (p3_items[i.val - (e1 + e2)]'(by omega)).1 - 2
        else 0)
    (hlp_pt : ∀ i : Fin (e1 + e2 + e3 - 1),
      lp_p i + lp_q i + lp_t i =
        if h0 : i.val = 0 then W0.2
        else if h1 : i.val = 1 then W1.2
        else if hp1 : i.val < 1 + e1 then (p1_items[i.val - 2]'(by omega)).2
        else if hp3 : e1 + e2 ≤ i.val then (p3_items[i.val - (e1 + e2)]'(by omega)).2
        else 0) :
    (List.ofFn (fun i : Fin (e1 + e2 + e3 - 1) => bw_f i + 2 * lp_f i) : Multiset ℕ) =
      ({W0.1 + 2 * W0.2, W1.1 + 2 * W1.2} : Multiset ℕ) +
      (p1_items.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) +
      Multiset.replicate (e2 - 1) 2 +
      (p3_items.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) := by
  have hL : List.ofFn (fun i : Fin (e1 + e2 + e3 - 1) => bw_f i + 2 * lp_f i) =
      (W0.1 + 2 * W0.2) :: (W1.1 + 2 * W1.2) ::
        (p1_items.map (fun u => u.1 + 2 * u.2) ++
          List.replicate (e2 - 1) 2 ++ p3_items.map (fun u => u.1 + 2 * u.2)) := by
    apply List.ext_getElem
    · simp [hp1_len, hp3_len]; omega
    · intro j hj1 hj2
      have hj : j < e1 + e2 + e3 - 1 := by simpa using hj1
      simp only [List.getElem_ofFn, hbw_eq, hlp_eq]
      have heb_j := heb_pt ⟨j, hj⟩
      have hlp_j := hlp_pt ⟨j, hj⟩
      by_cases h0 : j = 0
      · subst h0
        simp only [↓reduceDIte] at heb_j hlp_j
        simp only [show (0 : ℕ) < 2 by omega, ↓reduceIte, List.getElem_cons_zero]
        clear * - hW0 heb_j hlp_j; omega
      · by_cases h1 : j = 1
        · subst h1
          simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceDIte] at heb_j hlp_j
          simp only [show (1 : ℕ) < 2 by omega, ↓reduceIte, List.getElem_cons_succ, List.getElem_cons_zero]
          clear * - hW1 heb_j hlp_j; omega
        · cases j with
          | zero => omega
          | succ j =>
            cases j with
            | zero => omega
            | succ j =>
              have hne0 : j + 1 + 1 ≠ 0 := by omega
              have hne1 : j + 1 + 1 ≠ 1 := by omega
              have hnot2 : ¬ (j + 1 + 1 < 2) := by omega
              simp only [hne0, hne1, ↓reduceDIte] at heb_j hlp_j
              simp only [hnot2, ↓reduceIte]
              by_cases hp1 : j + 1 + 1 < 1 + e1
              · simp only [hp1, ↓reduceDIte, show j + 1 + 1 - 2 = j by omega] at heb_j hlp_j
                have hge := hp1_ge2 (p1_items[j]'(by omega)) (List.getElem_mem (by omega))
                rw [List.getElem_cons_succ, List.getElem_cons_succ,
                  List.getElem_append_left (by simp [hp1_len]; omega),
                  List.getElem_append_left (by simp [hp1_len]; omega), List.getElem_map]
                clear * - hge heb_j hlp_j; omega
              · by_cases hp3 : e1 + e2 ≤ j + 1 + 1
                · simp only [hp1, hp3, ↓reduceDIte] at heb_j hlp_j
                  have hge := hp3_ge2 (p3_items[j + 1 + 1 - (e1 + e2)]'(by omega)) (List.getElem_mem (by omega))
                  rw [List.getElem_cons_succ, List.getElem_cons_succ,
                    List.getElem_append_right (by simp [hp1_len]; omega), List.getElem_map]
                  have hidx : j - (List.map (fun u : ℕ × ℕ => u.1 + 2 * u.2) p1_items ++ List.replicate (e2 - 1) 2).length =
                      j + 1 + 1 - (e1 + e2) := by simp [hp1_len]; omega
                  simp only [hidx]
                  clear * - hge heb_j hlp_j; omega
                · simp only [hp1, hp3, ↓reduceDIte] at heb_j hlp_j
                  rw [List.getElem_cons_succ, List.getElem_cons_succ,
                    List.getElem_append_left (by simp [hp1_len]; omega),
                    List.getElem_append_right (by simp [hp1_len]; omega), List.getElem_replicate]
                  clear * - heb_j hlp_j; omega
  rw [hL]
  simp only [multiset_coe_cons_eq, multiset_coe_append_eq, Multiset.coe_replicate, Multiset.insert_eq_cons,
    ← Multiset.singleton_add]
  abel

private lemma thetaWW_realize_2B2 {d p q t s c1 c2 e1 e2 e3 U_unlp : ℕ} {b : Multiset ℕ}
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (_hc1 : 1 ≤ c1)
    (hdA : p + q + t + s = d) (hdC : 2 * c2 + c1 = d)
    (W0 W1 : ℕ × ℕ) (hW0 : 3 ≤ W0.1) (hW1 : 3 ≤ W1.1)
    (p1_items p3_items : List (ℕ × ℕ)) (out0 out1 out2 : List ℕ)
    (hp1_len : p1_items.length = e1 - 1) (hp3_len : p3_items.length = e3 - 1)
    (hp1_ge2 : ∀ u ∈ p1_items, 2 ≤ u.1) (hp3_ge2 : ∀ u ∈ p3_items, 2 ≤ u.1)
    (mr0 mr1 mr2 u0 u1 u2 d0 d1 d2 : ℕ)
    (hu_tot : u0 + u1 + u2 = U_unlp)
    (h2u0 : 2 * u0 ≤ mr0) (h2u1 : 2 * u1 ≤ mr1) (h2u2 : 2 * u2 ≤ mr2)
    (hmr_tot : mr0 + mr1 + mr2 = 2 * U_unlp + c1)
    (hF0 : e1 + e2 + (2 * out0.length + out0.sum) + mr0 + d0 = p)
    (hF1 : e2 + e3 + (2 * out1.length + out1.sum) + mr1 + d1 = q)
    (hF2 : e1 + e3 + (2 * out2.length + out2.sum) + mr2 + d2 = t)
    (hs_tot : out0.sum + out1.sum + out2.sum + (d0 + d1 + d2) = s)
    (heb_sum : (p1_items.map (fun u => u.1 - 2)).sum + (p3_items.map (fun u => u.1 - 2)).sum +
        ((W0.1 - 3) + (W1.1 - 3)) =
        (out0.length + (mr0 - u0)) + (out1.length + (mr1 - u1)) + (out2.length + (mr2 - u2)))
    (heb_h1 : (p1_items.map (fun u => u.1 - 2)).sum ≤
        (out0.length + (mr0 - u0)) + (out2.length + (mr2 - u2)))
    (heb_h3 : (p3_items.map (fun u => u.1 - 2)).sum ≤
        (out1.length + (mr1 - u1)) + (out2.length + (mr2 - u2)))
    (hlp_sum : (p1_items.map Prod.snd).sum + (p3_items.map Prod.snd).sum + (W0.2 + W1.2) = d0 + d1 + d2)
    (hlp_h1 : (p1_items.map Prod.snd).sum ≤ d0 + d2)
    (hlp_h3 : (p3_items.map Prod.snd).sum ≤ d1 + d2)
    (hb_eq : ({W0.1 + 2 * W0.2, W1.1 + 2 * W1.2} : Multiset ℕ) +
      (p1_items.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) +
      Multiset.replicate (e2 - 1) 2 +
      (p3_items.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) +
      ((out0 ++ out1 ++ out2).map (fun lp => 1 + 2 * lp) : Multiset ℕ) +
      Multiset.replicate U_unlp 1 = b) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧
      fullCycleType z = Multiset.replicate c2 2 + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  let M := e1 + e2 + e3
  let nb0 := M - 1
  let nc0 := M
  have hbase := thetaWW_facesState he1 he2 he3
  let p1_eb : Fin (e1 - 1) → ℕ := fun i => (p1_items[i.val]'(by omega)).1 - 2
  let p3_eb : Fin (e3 - 1) → ℕ := fun i => (p3_items[i.val]'(by omega)).1 - 2
  have hp1_eb_sum : ∑ i, p1_eb i = (p1_items.map (fun u => u.1 - 2)).sum := by
    rw [(list_ofFn_sum p1_eb).symm]; congr 1; apply List.ext_getElem
    · simp [hp1_len]
    · intro j hj1 hj2; simp [p1_eb]
  have hp3_eb_sum : ∑ i, p3_eb i = (p3_items.map (fun u => u.1 - 2)).sum := by
    rw [(list_ofFn_sum p3_eb).symm]; congr 1; apply List.ext_getElem
    · simp [hp3_len]
    · intro j hj1 hj2; simp [p3_eb]
  rcases thetaWW_split3_vecs (W0.1 - 3) (W1.1 - 3)
      (out0.length + (mr0 - u0)) (out1.length + (mr1 - u1)) (out2.length + (mr2 - u2))
      he1 he2 he3 p1_eb p3_eb
      (by rw [hp1_eb_sum, hp3_eb_sum]; exact heb_sum)
      (by rw [hp1_eb_sum]; exact heb_h1) (by rw [hp3_eb_sum]; exact heb_h3) with
    ⟨eb_p, eb_q, eb_t, heb_p_sum, heb_q_sum, heb_t_sum, hbp_sup, hbq_sup, hbt_sup, heb_pt⟩
  rcases split_excess_vec eb_p out0.length (by rw [heb_p_sum]; omega) with ⟨eb_p_out, eb_p_for, hp_of, hp_out_s⟩
  rcases split_excess_vec eb_q out1.length (by rw [heb_q_sum]; omega) with ⟨eb_q_out, eb_q_for, hq_of, hq_out_s⟩
  rcases split_excess_vec eb_t out2.length (by rw [heb_t_sum]; omega) with ⟨eb_t_out, eb_t_for, ht_of, ht_out_s⟩
  have hp_for_s : ∑ i, eb_p_for i = mr0 - u0 := by
    have h1 := Finset.sum_add_distrib (f := eb_p_out) (g := eb_p_for) (s := Finset.univ)
    have h2 : ∑ i, (eb_p_out i + eb_p_for i) = ∑ i, eb_p i := Finset.sum_congr rfl (fun i _ => hp_of i)
    omega
  have hq_for_s : ∑ i, eb_q_for i = mr1 - u1 := by
    have h1 := Finset.sum_add_distrib (f := eb_q_out) (g := eb_q_for) (s := Finset.univ)
    have h2 : ∑ i, (eb_q_out i + eb_q_for i) = ∑ i, eb_q i := Finset.sum_congr rfl (fun i _ => hq_of i)
    omega
  have ht_for_s : ∑ i, eb_t_for i = mr2 - u2 := by
    have h1 := Finset.sum_add_distrib (f := eb_t_out) (g := eb_t_for) (s := Finset.univ)
    have h2 : ∑ i, (eb_t_out i + eb_t_for i) = ∑ i, eb_t i := Finset.sum_congr rfl (fun i _ => ht_of i)
    omega
  have hwt_p : ∀ i : Fin nb0, 0 < eb_p i →
      (i.val < 2 ∨ (i.val < 1 + e1 ∧ ((1 : Fin 3).val = 0 ∨ (1 : Fin 3).val = 1)) ∨
        (1 + e1 ≤ i.val ∧ i.val < e1 + e2 ∧ ((1 : Fin 3).val = 1 ∨ (1 : Fin 3).val = 2)) ∨
        (e1 + e2 ≤ i.val ∧ ((1 : Fin 3).val = 2 ∨ (1 : Fin 3).val = 0))) := fun i hi =>
    Or.inr (Or.inl ⟨hbp_sup i hi, Or.inr rfl⟩)
  have hwt_q : ∀ i : Fin nb0, 0 < eb_q i →
      (i.val < 2 ∨ (i.val < 1 + e1 ∧ ((2 : Fin 3).val = 0 ∨ (2 : Fin 3).val = 1)) ∨
        (1 + e1 ≤ i.val ∧ i.val < e1 + e2 ∧ ((2 : Fin 3).val = 1 ∨ (2 : Fin 3).val = 2)) ∨
        (e1 + e2 ≤ i.val ∧ ((2 : Fin 3).val = 2 ∨ (2 : Fin 3).val = 0))) := fun i hi => by
    rcases hbq_sup i hi with h0 | h3
    · exact Or.inl h0
    · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inl rfl⟩))
  have hwt_t : ∀ i : Fin nb0, 0 < eb_t i →
      (i.val < 2 ∨ (i.val < 1 + e1 ∧ ((0 : Fin 3).val = 0 ∨ (0 : Fin 3).val = 1)) ∨
        (1 + e1 ≤ i.val ∧ i.val < e1 + e2 ∧ ((0 : Fin 3).val = 1 ∨ (0 : Fin 3).val = 2)) ∨
        (e1 + e2 ≤ i.val ∧ ((0 : Fin 3).val = 2 ∨ (0 : Fin 3).val = 0))) := fun i hi => by
    rcases hbt_sup i hi with h1 | h3
    · exact Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inr rfl⟩))
  have hs1 := facesState_replace_F (vec3_upd1 _ _ _ _)
    (facesState_add_looped_12_list out0 (1 : Fin 3) eb_p_out hbase
      (fun i hi => hwt_p i (by have := hp_of i; omega)) hp_out_s)
  have hs2 := facesState_replace_F (vec3_upd2 _ _ _ _)
    (facesState_add_looped_12_list out1 (2 : Fin 3) eb_q_out hs1
      (fun i hi => hwt_q i (by have := hq_of i; omega)) hq_out_s)
  have hs3 := facesState_replace_F (vec3_upd0 _ _ _ _)
    (facesState_add_looped_12_list out2 (0 : Fin 3) eb_t_out hs2
      (fun i hi => hwt_t i (by have := ht_of i; omega)) ht_out_s)
  have hg1 := facesState_grow_forest_face mr0 (1 : Fin 3) eb_p_for (fun _ => 0)
    (Multiset.replicate u0 1) (Multiset.replicate u0 2 + Multiset.replicate (mr0 - 2 * u0) 1)
    hs3 (fun i hi => hwt_p i (by have := hp_of i; omega)) (fun _ h => by omega)
    (by simp; omega)
    (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega)
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with h | h
      · rw [(Multiset.mem_replicate.mp h).2]; omega
      · rw [(Multiset.mem_replicate.mp h).2]; omega)
    (by simp [hp_for_s]; omega) (by simp; omega) (fun hm => by simp [hp_for_s]; omega)
  rcases hg1 with ⟨nb1, nc1, hnb1, hnc1, bw1, bc1, _, _, _, hbw1_p, hbc1_p, hbw1_m, hbc1_m, hwt1_p, _, _, _, _, hst1⟩
  have hst1t := facesState_replace_F (vec3_upd1 _ _ _ _) (facesState_trim hnb1 hnc1 hst1)
  have htb1 := tail_of_grow_pre hnb1 hbw1_p hbw1_m
  have htc1 := tail_of_grow_pre hnc1 hbc1_p hbc1_m
  have hg2 := facesState_grow_forest_face mr1 (2 : Fin 3) eb_q_for (fun _ => 0)
    (Multiset.replicate u1 1) (Multiset.replicate u1 2 + Multiset.replicate (mr1 - 2 * u1) 1)
    hst1t (fun i hi => hwt1_p i 2 (hwt_q i (by have := hq_of i; omega))) (fun _ h => by omega)
    (by simp; omega)
    (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega)
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with h | h
      · rw [(Multiset.mem_replicate.mp h).2]; omega
      · rw [(Multiset.mem_replicate.mp h).2]; omega)
    (by simp [hq_for_s]; omega) (by simp; omega) (fun hm => by simp [hq_for_s]; omega)
  rcases hg2 with ⟨nb2, nc2, hnb2, hnc2, bw2, bc2, _, _, _, hbw2_p, hbc2_p, hbw2_m, hbc2_m, hwt2_p, _, _, _, _, hst2⟩
  have hst2t := facesState_replace_F (vec3_upd2 _ _ _ _) (facesState_trim hnb2 hnc2 hst2)
  have htb2 := tail_of_grow_pre hnb2 hbw2_p hbw2_m
  have htc2 := tail_of_grow_pre hnc2 hbc2_p hbc2_m
  have hg3 := facesState_grow_forest_face mr2 (0 : Fin 3) eb_t_for (fun _ => 0)
    (Multiset.replicate u2 1) (Multiset.replicate u2 2 + Multiset.replicate (mr2 - 2 * u2) 1)
    hst2t (fun i hi => hwt2_p i 0 (hwt1_p i 0 (hwt_t i (by have := ht_of i; omega)))) (fun _ h => by omega)
    (by simp; omega)
    (fun x hx => by rw [(Multiset.mem_replicate.mp hx).2]; omega)
    (fun y hy => by
      rcases Multiset.mem_add.mp hy with h | h
      · rw [(Multiset.mem_replicate.mp h).2]; omega
      · rw [(Multiset.mem_replicate.mp h).2]; omega)
    (by simp [ht_for_s]; omega) (by simp; omega) (fun hm => by simp [ht_for_s]; omega)
  rcases hg3 with ⟨nb3, nc3, hnb3, hnc3, bw3, bc3, _, _, _, hbw3_p, hbc3_p, hbw3_m, hbc3_m, hwt3_p, _, _, _, _, hst3⟩
  have hst3t := facesState_replace_F (vec3_upd0 _ _ _ _) (facesState_trim hnb3 hnc3 hst3)
  have htb3 := tail_of_grow_pre hnb3 hbw3_p hbw3_m
  have htc3 := tail_of_grow_pre hnc3 hbc3_p hbc3_m
  let p1_lp : Fin (e1 - 1) → ℕ := fun i => (p1_items[i.val]'(by omega)).2
  let p3_lp : Fin (e3 - 1) → ℕ := fun i => (p3_items[i.val]'(by omega)).2
  have hp1_lp_sum : ∑ i, p1_lp i = (p1_items.map Prod.snd).sum := by
    rw [(list_ofFn_sum p1_lp).symm]; congr 1; apply List.ext_getElem
    · simp [hp1_len]
    · intro j hj1 hj2; simp [p1_lp]
  have hp3_lp_sum : ∑ i, p3_lp i = (p3_items.map Prod.snd).sum := by
    rw [(list_ofFn_sum p3_lp).symm]; congr 1; apply List.ext_getElem
    · simp [hp3_len]
    · intro j hj1 hj2; simp [p3_lp]
  rcases thetaWW_split3_vecs W0.2 W1.2 d0 d1 d2 he1 he2 he3 p1_lp p3_lp
      (by rw [hp1_lp_sum, hp3_lp_sum]; exact hlp_sum)
      (by rw [hp1_lp_sum]; exact hlp_h1) (by rw [hp3_lp_sum]; exact hlp_h3) with
    ⟨lp_p, lp_q, lp_t, hlp_p_sum, hlp_q_sum, hlp_t_sum, hlp_p_sup, hlp_q_sup, hlp_t_sup, hlp_pt⟩
  let lpM : Fin nb0 → Fin 3 → ℕ := fun i f =>
    if f = 1 then lp_p i else if f = 2 then lp_q i else lp_t i
  have hlpM_wt : ∀ i f, 0 < lpM i f → _ := fun i f hpos => by
    apply hwt3_p i f; apply hwt2_p i f; apply hwt1_p i f
    dsimp only [lpM] at hpos
    fin_cases f
    · rcases hlp_t_sup i hpos with h1 | h3
      · exact Or.inr (Or.inl ⟨h1, Or.inl rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inr rfl⟩))
    · exact Or.inr (Or.inl ⟨hlp_p_sup i hpos, Or.inr rfl⟩)
    · rcases hlp_q_sup i hpos with h0 | h3
      · exact Or.inl h0
      · exact Or.inr (Or.inr (Or.inr ⟨h3, Or.inl rfl⟩))
  have hlp_col1 : ∑ i : Fin nb0, lpM i 1 = d0 := by simpa [lpM] using hlp_p_sum
  have hlp_col2 : ∑ i : Fin nb0, lpM i 2 = d1 := by simpa [lpM] using hlp_q_sum
  have hlp_col0 : ∑ i : Fin nb0, lpM i 0 = d2 := by simpa [lpM] using hlp_t_sum
  have hlp_tot_sum : ∑ i : Fin nb0, ∑ f : Fin 3, lpM i f = d0 + d1 + d2 := by
    rw [Finset.sum_comm, Fin.sum_univ_three, hlp_col0, hlp_col1, hlp_col2]; omega
  have hst4 := facesState_add_loop2_many hst3t lpM hlpM_wt
  have hd_fin : 2 * (e1 + e2 + e3) + 2 * out0.length + 2 * out0.sum +
      2 * out1.length + 2 * out1.sum + 2 * out2.length + 2 * out2.sum +
      mr0 + mr1 + mr2 + 2 * (∑ i, ∑ f, lpM i f) = d := by
    rw [hlp_tot_sum]; clear * - hdA hF0 hF1 hF2 hs_tot; omega
  rcases facesState_to_realizable (facesState_cast hd_fin hst4) with ⟨x, y, z, hfx, hfy, hfz, hxyz, htr⟩
  refine ⟨x, y, z, ?_, ?_, ?_, hxyz, htr⟩
  · rw [hfx, hlp_tot_sum]
    have hs_eq : 0 + out0.sum + out1.sum + out2.sum + (d0 + d1 + d2) = s := by omega
    rw [hs_eq]
    have hF_eval : (List.ofFn (fun f : Fin 3 =>
        ![e1 + e3 + (2 * out2.length + out2.sum) + mr2,
          e1 + e2 + (2 * out0.length + out0.sum) + mr0,
          e2 + e3 + (2 * out1.length + out1.sum) + mr1] f + ∑ i, lpM i f) : Multiset ℕ) = {t, p, q} := by
      rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      have h1f : (Fin.succ 0 : Fin 3) = 1 := rfl
      have h2f : ((Fin.succ 0).succ : Fin 3) = 2 := rfl
      rw [h1f, h2f, hlp_col0, hlp_col1, hlp_col2]
      change ({e1 + e3 + (2 * out2.length + out2.sum) + mr2 + d2,
               e1 + e2 + (2 * out0.length + out0.sum) + mr0 + d0,
               e2 + e3 + (2 * out1.length + out1.sum) + mr1 + d1} : Multiset ℕ) = {t, p, q}
      rw [hF2, hF0, hF1]
    rw [hF_eval]
    apply Multiset.ext.mpr; intro m
    simp only [Multiset.count_add, Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega
  · rw [hfy, htb3, htb2, htb1]
    have hbw_eq : ∀ j : Fin nb0, bw3 (Fin.castLE hnb3 j) =
        (if j.val < 2 then 3 else 2) + (eb_p j + eb_q j + eb_t j) := fun j => by
      rw [hbw3_p j, hbw2_p j, hbw1_p j]
      have := hp_of j; have := hq_of j; have := ht_of j; omega
    have hlp_eq : ∀ j : Fin nb0, ∑ f : Fin 3, lpM j f = lp_p j + lp_q j + lp_t j := fun j => by
      rw [Fin.sum_univ_three]
      simp only [lpM, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte]; omega
    have hbw_main := thetaWW_bw_main_eq he1 he2 he3 W0 W1 hW0 hW1 p1_items p3_items
      hp1_len hp3_len hp1_ge2 hp3_ge2
      (fun i => bw3 (Fin.castLE hnb3 i)) (fun i => ∑ f : Fin 3, lpM i f)
      eb_p eb_q eb_t lp_p lp_q lp_t hbw_eq hlp_eq heb_pt hlp_pt
    rw [hbw_main, ← hb_eq]
    simp only [List.map_append, multiset_coe_append_eq]
    apply Multiset.ext.mpr; intro m
    simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_zero]
    clear * - hu_tot; split_ifs <;> omega
  · rw [hfz, htc3, htc2, htc1, hlp_tot_sum]
    have hbc_main : (List.ofFn (fun j : Fin nc0 => bc3 (Fin.castLE hnc3 j)) : Multiset ℕ) =
        Multiset.replicate nc0 2 := by
      have hfn : (fun j : Fin nc0 => bc3 (Fin.castLE hnc3 j)) = fun _ => 2 := by
        funext j; rw [hbc3_p j, hbc2_p j, hbc1_p j]
      rw [hfn, List.ofFn_const]; rfl
    rw [hbc_main]
    have hc2_eq : nc0 + (out0.length + out0.sum) + (out1.length + out1.sum) +
        (out2.length + out2.sum) + U_unlp + (d0 + d1 + d2) = c2 := by
      clear * - hdA hdC hF0 hF1 hF2 hs_tot hmr_tot; omega
    have hc1_eq : (mr0 - 2 * u0) + (mr1 - 2 * u1) + (mr2 - 2 * u2) = c1 := by
      clear * - h2u0 h2u1 h2u2 hu_tot hmr_tot; omega
    apply Multiset.ext.mpr; intro m
    simp only [Multiset.count_add, Multiset.count_replicate, Multiset.count_zero]
    clear * - hc2_eq hc1_eq hu_tot; split_ifs <;> omega

private lemma s2b_box_to_params {U_unlp c1 W_lp w0 w1 w2 rr0 rr1 rr2 eb_sh lp_fr S_oth base_lp P1 P1_lp P3 P3_lp : ℕ}
    (hU : 1 ≤ U_unlp) (hc1 : 1 ≤ c1)
    (hw_tot : w0 + w1 + w2 = W_lp)
    (hS_eq : S_oth + eb_sh = W_lp + U_unlp + c1)
    (hP_sum : P1 + P3 = S_oth) (hPlp_sum : P1_lp + P3_lp = base_lp)
    (hrr_tot : rr0 + rr1 + rr2 = 2 * U_unlp + c1 + lp_fr + base_lp)
    (hg1_lp : P1_lp ≤ rr0 + rr2) (hg1_A : P1 + P1_lp ≤ rr0 + rr2 + w0 + w2)
    (hg1_B : 2 * P1 + P1_lp ≤ rr0 + rr2 + c1 + 2 * (w0 + w2))
    (hg3_lp : P3_lp ≤ rr1 + rr2) (hg3_A : P3 + P3_lp ≤ rr1 + rr2 + w1 + w2)
    (hg3_B : 2 * P3 + P3_lp ≤ rr1 + rr2 + c1 + 2 * (w1 + w2))
    (hP1_cap : P1 ≤ w0 + w2 + U_unlp + c1) (hP3_cap : P3 ≤ w1 + w2 + U_unlp + c1)
    (hpar_ok : 1 ≤ lp_fr + base_lp ∨ 2 ≤ c1 ∨ ¬ (rr0 % 2 = 1 ∧ rr1 % 2 = 1 ∧ rr2 % 2 = 1)) :
    ∃ mr0 mr1 mr2 u0 u1 u2 d0 d1 d2 : ℕ,
      u0 + u1 + u2 = U_unlp ∧ 2 * u0 ≤ mr0 ∧ 2 * u1 ≤ mr1 ∧ 2 * u2 ≤ mr2 ∧
      mr0 + mr1 + mr2 = 2 * U_unlp + c1 ∧
      mr0 + d0 = rr0 ∧ mr1 + d1 = rr1 ∧ mr2 + d2 = rr2 ∧
      S_oth + eb_sh = (w0 + (mr0 - u0)) + (w1 + (mr1 - u1)) + (w2 + (mr2 - u2)) ∧
      P1 ≤ (w0 + (mr0 - u0)) + (w2 + (mr2 - u2)) ∧
      P3 ≤ (w1 + (mr1 - u1)) + (w2 + (mr2 - u2)) ∧
      P1_lp + P3_lp + lp_fr = d0 + d1 + d2 ∧
      P1_lp ≤ d0 + d2 ∧ P3_lp ≤ d1 + d2 := by
  obtain ⟨tot_m, htot_m⟩ : ∃ x, x = 2 * U_unlp + c1 := ⟨_, rfl⟩
  obtain ⟨L0, hL0⟩ : ∃ x, x = rr0 - (lp_fr + P1_lp) := ⟨_, rfl⟩
  obtain ⟨U0, hU0⟩ : ∃ x, x = min rr0 (min (tot_m + W_lp - w0 - P3) (2 * (W_lp + U_unlp + c1 - w0 - P3))) := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ x, x = rr1 - (lp_fr + P3_lp) := ⟨_, rfl⟩
  obtain ⟨U1, hU1⟩ : ∃ x, x = min rr1 (min (tot_m + W_lp - w1 - P1) (2 * (W_lp + U_unlp + c1 - w1 - P1))) := ⟨_, rfl⟩
  have hL0U0 : L0 ≤ U0 := by
    rw [hL0, hU0, htot_m]; clear * - hw_tot hS_eq hP_sum hPlp_sum hrr_tot hg3_A hg3_B; omega
  have hL1U1 : L1 ≤ U1 := by
    rw [hL1, hU1, htot_m]; clear * - hw_tot hS_eq hP_sum hPlp_sum hrr_tot hg1_A hg1_B; omega
  have hL_sum : L0 + L1 ≤ tot_m := by
    rw [hL0, hL1, htot_m]; clear * - hPlp_sum hrr_tot hg1_lp hg3_lp; omega
  have hU_sum : tot_m ≤ U0 + U1 + rr2 := by
    rw [hU0, hU1, htot_m]
    clear * - hU hc1 hw_tot hS_eq hP_sum hPlp_sum hrr_tot hg1_A hg1_B hg3_A hg3_B hP1_cap hP3_cap; omega
  have hex_mr : ∃ mr0 mr1 mr2 : ℕ,
      L0 ≤ mr0 ∧ mr0 ≤ U0 ∧ L1 ≤ mr1 ∧ mr1 ≤ U1 ∧ mr2 ≤ rr2 ∧
      mr0 + mr1 + mr2 = tot_m ∧ mr0 / 2 + mr1 / 2 + mr2 / 2 ≥ U_unlp := by
    obtain ⟨m0, hm0⟩ : ∃ x, x = max L0 (min U0 (tot_m - L1 - rr2)) := ⟨_, rfl⟩
    obtain ⟨m1, hm1⟩ : ∃ x, x = max L1 (min U1 (tot_m - m0 - rr2)) := ⟨_, rfl⟩
    obtain ⟨m2, hm2⟩ : ∃ x, x = tot_m - m0 - m1 := ⟨_, rfl⟩
    have hm_ok : L0 ≤ m0 ∧ m0 ≤ U0 ∧ L1 ≤ m1 ∧ m1 ≤ U1 ∧ m2 ≤ rr2 ∧ m0 + m1 + m2 = tot_m := by
      clear * - hm0 hm1 hm2 hL0U0 hL1U1 hL_sum hU_sum; omega
    by_cases hdiv : m0 / 2 + m1 / 2 + m2 / 2 ≥ U_unlp
    · exact ⟨m0, m1, m2, hm_ok.1, hm_ok.2.1, hm_ok.2.2.1, hm_ok.2.2.2.1, hm_ok.2.2.2.2.1, hm_ok.2.2.2.2.2, hdiv⟩
    · have hc1_1 : c1 = 1 := by clear * - hc1 htot_m hm_ok hdiv; omega
      have hodd : m0 % 2 = 1 ∧ m1 % 2 = 1 ∧ m2 % 2 = 1 := by
        clear * - hc1_1 htot_m hm_ok hdiv; omega
      by_cases h01 : m0 + 1 ≤ U0 ∧ L1 + 1 ≤ m1
      · exact ⟨m0 + 1, m1 - 1, m2, by clear * - hm_ok; omega, h01.1, by clear * - h01; omega,
          by clear * - hm_ok; omega, hm_ok.2.2.2.2.1, by clear * - hm_ok h01; omega,
          by clear * - hm_ok hodd htot_m hc1_1 h01; omega⟩
      by_cases h10 : L0 + 1 ≤ m0 ∧ m1 + 1 ≤ U1
      · exact ⟨m0 - 1, m1 + 1, m2, by clear * - h10; omega, by clear * - hm_ok; omega,
          by clear * - hm_ok; omega, h10.2, hm_ok.2.2.2.2.1, by clear * - hm_ok h10; omega,
          by clear * - hm_ok hodd htot_m hc1_1 h10; omega⟩
      by_cases h02 : m0 + 1 ≤ U0 ∧ 1 ≤ m2
      · exact ⟨m0 + 1, m1, m2 - 1, by clear * - hm_ok; omega, h02.1, hm_ok.2.2.1, hm_ok.2.2.2.1,
          by clear * - hm_ok; omega, by clear * - hm_ok h02; omega,
          by clear * - hm_ok hodd htot_m hc1_1 h02; omega⟩
      by_cases h20 : L0 + 1 ≤ m0 ∧ m2 + 1 ≤ rr2
      · exact ⟨m0 - 1, m1, m2 + 1, by clear * - h20; omega, by clear * - hm_ok; omega,
          hm_ok.2.2.1, hm_ok.2.2.2.1, h20.2, by clear * - hm_ok h20; omega,
          by clear * - hm_ok hodd htot_m hc1_1 h20; omega⟩
      by_cases h12 : m1 + 1 ≤ U1 ∧ 1 ≤ m2
      · exact ⟨m0, m1 + 1, m2 - 1, hm_ok.1, hm_ok.2.1, by clear * - hm_ok; omega, h12.1,
          by clear * - hm_ok; omega, by clear * - hm_ok h12; omega,
          by clear * - hm_ok hodd htot_m hc1_1 h12; omega⟩
      by_cases h21 : L1 + 1 ≤ m1 ∧ m2 + 1 ≤ rr2
      · exact ⟨m0, m1 - 1, m2 + 1, hm_ok.1, hm_ok.2.1, by clear * - h21; omega,
          by clear * - hm_ok; omega, h21.2, by clear * - hm_ok h21; omega,
          by clear * - hm_ok hodd htot_m hc1_1 h21; omega⟩
      exfalso
      have hm0U : m0 = U0 := by clear * - hm_ok hodd h02; omega
      have hm1U : m1 = U1 := by clear * - hm_ok hodd h12; omega
      have hm0_rr0 : m0 = rr0 := by
        by_contra hne
        have hlt : m0 < rr0 := by rw [hU0] at hm0U; clear * - hm0U hne; omega
        have hm0_eq : m0 = min (tot_m + W_lp - w0 - P3) (2 * (W_lp + U_unlp + c1 - w0 - P3)) := by
          rw [hU0] at hm0U; clear * - hm0U hlt; omega
        have hne_ev : m0 ≠ 2 * (W_lp + U_unlp + c1 - w0 - P3) := by clear * - hodd; omega
        have hm0_B : m0 = tot_m + W_lp - w0 - P3 ∧ m0 < 2 * (W_lp + U_unlp + c1 - w0 - P3) := by
          clear * - hm0_eq hne_ev; omega
        clear * - hm0_B hm_ok hodd htot_m hc1_1; omega
      have hm1_rr1 : m1 = rr1 := by
        by_contra hne
        have hlt : m1 < rr1 := by rw [hU1] at hm1U; clear * - hm1U hne; omega
        have hm1_eq : m1 = min (tot_m + W_lp - w1 - P1) (2 * (W_lp + U_unlp + c1 - w1 - P1)) := by
          rw [hU1] at hm1U; clear * - hm1U hlt; omega
        have hne_ev : m1 ≠ 2 * (W_lp + U_unlp + c1 - w1 - P1) := by clear * - hodd; omega
        have hm1_B : m1 = tot_m + W_lp - w1 - P1 ∧ m1 < 2 * (W_lp + U_unlp + c1 - w1 - P1) := by
          clear * - hm1_eq hne_ev; omega
        clear * - hm1_B hm_ok hodd htot_m hc1_1; omega
      have hno_spos : ¬ (1 ≤ lp_fr + base_lp) := by
        intro hs_pos
        have hm2_lt : m2 + 1 ≤ rr2 := by clear * - hm_ok hm0_rr0 hm1_rr1 htot_m hrr_tot hs_pos; omega
        have hm0L : m0 = L0 := by clear * - hm_ok hm2_lt h20; omega
        have hm1L : m1 = L1 := by clear * - hm_ok hm2_lt h21; omega
        clear * - hm0_rr0 hm1_rr1 hm0L hm1L hL0 hL1 hodd hPlp_sum hs_pos; omega
      rcases hpar_ok with hs_pos | hc1_2 | hnot_odd
      · exact hno_spos hs_pos
      · clear * - hc1_1 hc1_2; omega
      · have hs0 : lp_fr + base_lp = 0 := by clear * - hno_spos; omega
        have hm2_rr2 : m2 = rr2 := by clear * - hm_ok hm0_rr0 hm1_rr1 htot_m hrr_tot hs0; omega
        exact hnot_odd ⟨by clear * - hm0_rr0 hodd; omega,
          by clear * - hm1_rr1 hodd; omega, by clear * - hm2_rr2 hodd; omega⟩
  rcases hex_mr with ⟨mr0, mr1, mr2, hm0L, hm0U, hm1L, hm1U, hm2U, hmsum, hdiv⟩
  obtain ⟨u0_lo, hu0_lo⟩ : ∃ x, x = P3 + U_unlp - (w1 + w2 + mr1 + mr2) := ⟨_, rfl⟩
  obtain ⟨u1_lo, hu1_lo⟩ : ∃ x, x = P1 + U_unlp - (w0 + w2 + mr0 + mr2) := ⟨_, rfl⟩
  have hm0_le_rr0 : mr0 ≤ rr0 := by rw [hU0] at hm0U; clear * - hm0U; omega
  have hm1_le_rr1 : mr1 ≤ rr1 := by rw [hU1] at hm1U; clear * - hm1U; omega
  have hu0_lo_le : u0_lo ≤ mr0 / 2 := by
    rw [hU0, htot_m] at hm0U
    have hm0_c : mr0 ≤ 2 * (W_lp + U_unlp + c1 - w0 - P3) := by clear * - hm0U; omega
    clear * - hw_tot htot_m hmsum hP3_cap hm0_c hu0_lo; omega
  have hu1_lo_le : u1_lo ≤ mr1 / 2 := by
    rw [hU1, htot_m] at hm1U
    have hm1_c : mr1 ≤ 2 * (W_lp + U_unlp + c1 - w1 - P1) := by clear * - hm1U; omega
    clear * - hw_tot htot_m hmsum hP1_cap hm1_c hu1_lo; omega
  have hu0_lo_U : u0_lo ≤ U_unlp := by
    rw [hU0, htot_m] at hm0U
    have hm0_b : mr0 ≤ 2 * U_unlp + c1 + W_lp - w0 - P3 := by clear * - hm0U; omega
    clear * - hw_tot htot_m hmsum hP3_cap hm0_b hu0_lo; omega
  have hu1_lo_U : u1_lo ≤ U_unlp := by
    rw [hU1, htot_m] at hm1U
    have hm1_b : mr1 ≤ 2 * U_unlp + c1 + W_lp - w1 - P1 := by clear * - hm1U; omega
    clear * - hw_tot htot_m hmsum hP1_cap hm1_b hu1_lo; omega
  have hu_lo_sum : u0_lo + u1_lo ≤ U_unlp := by
    clear * - hw_tot hS_eq hP_sum htot_m hmsum hu0_lo hu1_lo hu0_lo_U hu1_lo_U; omega
  obtain ⟨v0, hv0⟩ : ∃ x, x = u0_lo + min (U_unlp - u0_lo - u1_lo) (mr0 / 2 - u0_lo) := ⟨_, rfl⟩
  obtain ⟨v1, hv1⟩ : ∃ x, x = u1_lo + min (U_unlp - v0 - u1_lo) (mr1 / 2 - u1_lo) := ⟨_, rfl⟩
  obtain ⟨v2, hv2⟩ : ∃ x, x = U_unlp - v0 - v1 := ⟨_, rfl⟩
  obtain ⟨d0, hd0⟩ : ∃ x, x = rr0 - mr0 := ⟨_, rfl⟩
  obtain ⟨d1, hd1⟩ : ∃ x, x = rr1 - mr1 := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ x, x = rr2 - mr2 := ⟨_, rfl⟩
  refine ⟨mr0, mr1, mr2, v0, v1, v2, d0, d1, d2, ?_, ?_, ?_, ?_, by rw [← htot_m]; exact hmsum,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear * - hu0_lo_le hu1_lo_le hu_lo_sum hdiv hv0 hv1 hv2; omega
  · clear * - hu0_lo_le hu1_lo_le hu_lo_sum hdiv hv0; omega
  · clear * - hu0_lo_le hu1_lo_le hu_lo_sum hdiv hv0 hv1; omega
  · clear * - hu0_lo_le hu1_lo_le hu_lo_sum hdiv hv0 hv1 hv2; omega
  · clear * - hd0 hm0_le_rr0; omega
  · clear * - hd1 hm1_le_rr1; omega
  · clear * - hd2 hm2U; omega
  · clear * - hw_tot hS_eq htot_m hmsum hu0_lo_le hu1_lo_le hu_lo_sum hdiv hv0 hv1 hv2; omega
  · clear * - hw_tot htot_m hmsum hu0_lo_le hu1_lo_le hu_lo_sum hdiv hu1_lo hv0 hv1 hv2; omega
  · clear * - hw_tot htot_m hmsum hu0_lo_le hu1_lo_le hu_lo_sum hdiv hu0_lo hv0 hv1 hv2; omega
  · clear * - hPlp_sum hrr_tot htot_m hmsum hm0_le_rr0 hm1_le_rr1 hm2U hd0 hd1 hd2; omega
  · rw [hL1] at hm1L
    clear * - hPlp_sum hrr_tot htot_m hmsum hm0_le_rr0 hm1L hm1_le_rr1 hm2U hd0 hd1 hd2; omega
  · rw [hL0] at hm0L
    clear * - hPlp_sum hrr_tot htot_m hmsum hm0L hm0_le_rr0 hm1_le_rr1 hm2U hd0 hd1 hd2; omega

private lemma nat_exists_max_in (P : ℕ → Prop) {a b : ℕ} (hab : a ≤ b) (ha : P a) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ P m ∧ (m < b → ¬ P (m + 1)) := by
  suffices h : ∀ n a, P a → ∃ m, a ≤ m ∧ m ≤ a + n ∧ P m ∧ (m < a + n → ¬ P (m + 1)) by
    rcases h (b - a) a ha with ⟨m, h1, h2, h3, h4⟩
    exact ⟨m, h1, by omega, h3, fun hlt => h4 (by omega)⟩
  intro n
  induction n with
  | zero => intro a ha; exact ⟨a, le_rfl, le_rfl, ha, fun h => by omega⟩
  | succ n ih =>
    intro a ha
    by_cases ha1 : P (a + 1)
    · rcases ih (a + 1) ha1 with ⟨m, h1, h2, h3, h4⟩
      exact ⟨m, by omega, by omega, h3, fun hlt => h4 (by omega)⟩
    · exact ⟨a, le_rfl, by omega, ha, fun _ => ha1⟩

private lemma nat_exists_min_in (P : ℕ → Prop) {a b : ℕ} (hab : a ≤ b) (hb : P b) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ P m ∧ (a < m → ¬ P (m - 1)) := by
  suffices h : ∀ n a, P (a + n) → ∃ m, a ≤ m ∧ m ≤ a + n ∧ P m ∧ (a < m → ¬ P (m - 1)) by
    rcases h (b - a) a (by rwa [Nat.add_sub_cancel' hab]) with ⟨m, h1, h2, h3, h4⟩
    exact ⟨m, h1, by omega, h3, h4⟩
  intro n
  induction n with
  | zero => intro a ha; exact ⟨a, le_rfl, le_rfl, ha, fun h => by omega⟩
  | succ n ih =>
    intro a ha
    by_cases hprev : P (a + n)
    · rcases ih a hprev with ⟨m, h1, h2, h3, h4⟩
      exact ⟨m, h1, by omega, h3, h4⟩
    · exact ⟨a + n + 1, by omega, le_rfl, ha, fun _ => by simpa using hprev⟩

private lemma list_extract_mem {α : Type*} {L : List α} {u : α} (hu : u ∈ L) :
    ∃ L' : List α, L'.length + 1 = L.length ∧ (L : Multiset α) = u ::ₘ (L' : Multiset α) := by
  rcases List.mem_iff_getElem.mp hu with ⟨idx, hidx, hget⟩
  let L' := L.take idx ++ L.drop (idx + 1)
  have hsp : L = L.take idx ++ u :: L.drop (idx + 1) := by
    have := List.take_append_drop idx L
    rw [List.drop_eq_getElem_cons hidx, hget] at this; exact this.symm
  refine ⟨L', ?_, ?_⟩
  · conv_rhs => rw [hsp]
    simp [L']; omega
  · conv_lhs => rw [hsp]
    simp only [L', multiset_coe_append_eq, multiset_coe_cons_eq, ← Multiset.singleton_add]
    abel

private def prefixFitCnt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | lp :: rest, cap => if 2 + lp ≤ cap then 1 + prefixFitCnt rest (cap - (2 + lp)) else 0

private lemma prefixFitCnt_le_len (lps : List ℕ) (cap : ℕ) : prefixFitCnt lps cap ≤ lps.length := by
  induction lps generalizing cap with
  | nil => simp [prefixFitCnt]
  | cons lp rest ih =>
    simp only [prefixFitCnt, List.length_cons]
    split_ifs <;> [have := ih (cap - (2 + lp)); skip] <;> omega

private lemma prefixFitCnt_sum_le (lps : List ℕ) (cap : ℕ) :
    ((lps.take (prefixFitCnt lps cap)).map (2 + ·)).sum ≤ cap := by
  induction lps generalizing cap with
  | nil => simp [prefixFitCnt]
  | cons lp rest ih =>
    simp only [prefixFitCnt]
    split_ifs with h
    · rw [Nat.add_comm 1, List.take_succ_cons, List.map_cons, List.sum_cons]
      have := ih (cap - (2 + lp)); omega
    · simp

private lemma prefixFitCnt_rem_lt (lps : List ℕ) (cap : ℕ) (hlt : prefixFitCnt lps cap < lps.length) :
    cap - ((lps.take (prefixFitCnt lps cap)).map (2 + ·)).sum < 2 + lps[prefixFitCnt lps cap]'hlt := by
  induction lps generalizing cap with
  | nil => simp at hlt
  | cons lp rest ih =>
    simp only [prefixFitCnt] at hlt ⊢
    split_ifs with h
    · simp only [if_pos h] at hlt
      have hlt' : prefixFitCnt rest (cap - (2 + lp)) < rest.length := by simp at hlt; omega
      have hrec := ih (cap - (2 + lp)) hlt'
      have htake : ((lp :: rest).take (1 + prefixFitCnt rest (cap - (2 + lp)))).map (2 + ·) =
          (2 + lp) :: (rest.take (prefixFitCnt rest (cap - (2 + lp)))).map (2 + ·) := by
        rw [Nat.add_comm 1, List.take_succ_cons, List.map_cons]
      have hget : (lp :: rest)[1 + prefixFitCnt rest (cap - (2 + lp))]'hlt =
          rest[prefixFitCnt rest (cap - (2 + lp))]'hlt' := by
        simp [Nat.add_comm 1]
      rw [htake, List.sum_cons, hget]; omega
    · simp only [if_neg h] at hlt ⊢; simp; omega

private lemma prefixFitCnt_mono (lps : List ℕ) {c1 c2 : ℕ} (h : c1 ≤ c2) :
    prefixFitCnt lps c1 ≤ prefixFitCnt lps c2 := by
  induction lps generalizing c1 c2 with
  | nil => simp [prefixFitCnt]
  | cons lp rest ih =>
    simp only [prefixFitCnt]
    split_ifs with h1 h2
    · have := ih (c1 := c1 - (2 + lp)) (c2 := c2 - (2 + lp)) (by omega); omega
    · omega
    · omega
    · exact le_rfl

private lemma prefixFitCnt_succ_le (lps : List ℕ) (cap : ℕ) :
    prefixFitCnt lps (cap + 1) ≤ prefixFitCnt lps cap + 1 := by
  by_contra hgt
  have hge : prefixFitCnt lps cap + 2 ≤ prefixFitCnt lps (cap + 1) := by omega
  have hlt_len : prefixFitCnt lps cap + 1 < lps.length := by
    have := prefixFitCnt_le_len lps (cap + 1); omega
  have hsum := prefixFitCnt_sum_le lps (cap + 1)
  have hmono_sum : ((lps.take (prefixFitCnt lps cap + 2)).map (2 + ·)).sum ≤
      ((lps.take (prefixFitCnt lps (cap + 1))).map (2 + ·)).sum := by
    have hsp : lps.take (prefixFitCnt lps (cap + 1)) =
        lps.take (prefixFitCnt lps cap + 2) ++
        (lps.drop (prefixFitCnt lps cap + 2)).take (prefixFitCnt lps (cap + 1) - (prefixFitCnt lps cap + 2)) := by
      have h1 := List.take_append_drop (prefixFitCnt lps cap + 2) (lps.take (prefixFitCnt lps (cap + 1)))
      rw [List.take_take, Nat.min_eq_left hge, List.drop_take] at h1; exact h1.symm
    rw [hsp, List.map_append, List.sum_append]; omega
  have h2step : ((lps.take (prefixFitCnt lps cap + 2)).map (2 + ·)).sum =
      ((lps.take (prefixFitCnt lps cap)).map (2 + ·)).sum +
      (2 + lps[prefixFitCnt lps cap]'(by omega)) +
      (2 + lps[prefixFitCnt lps cap + 1]'hlt_len) := by
    rw [show prefixFitCnt lps cap + 2 = (prefixFitCnt lps cap + 1) + 1 from rfl,
      List.take_succ_eq_append_getElem hlt_len,
      List.take_succ_eq_append_getElem (by omega)]
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
    omega
  have hrem := prefixFitCnt_rem_lt lps cap (by omega)
  omega

private lemma s2b_find_Wlp0_G3 {p q t s U_unlp c1 M e2 eb_sh lp_fr e1 W : ℕ}
    {rest_other p1_items p3_items : List (ℕ × ℕ)}
    (hpq : p ≤ q) (hqt : q ≤ t) (hU : 1 ≤ U_unlp) (hc1 : 1 ≤ c1)
    (_hM_ge3 : 3 ≤ M) (_hM_lt : M < p + q - 1) (he2_eq : e2 = max 1 (M - t))
    (hL_eq : rest_other.length = M - 2 - e2)
    (hrest_ge2 : ∀ u ∈ rest_other, 2 ≤ u.1)
    (hS_eq : (rest_other.map (fun u => u.1 - 2)).sum + eb_sh = U_unlp + c1)
    (hs_eq : (rest_other.map Prod.snd).sum + lp_fr = s) (hs1 : 1 ≤ s)
    (hR_tot : p + q + t = 2 * M + 2 * U_unlp + c1 + s)
    (hdom : ∀ u ∈ rest_other,
      (u.1 - 2) + u.2 ≤ eb_sh + lp_fr + 1 ∧
      (u.1 - 2) + u.2 ≤ 2 * eb_sh + lp_fr ∧
      2 * (u.1 - 2) + u.2 ≤ 2 * eb_sh + lp_fr + 1)
    (he_bounds : 1 ≤ max 1 (M - q) ∧ max 1 (M - q) ≤ min (p - e2) (M - e2 - 1) ∧
      min (p - e2) (M - e2 - 1) ≤ M - e2 - 1 ∧ min (p - e2) (M - e2 - 1) + e2 ≤ p)
    (he1_lo : max 1 (M - q) ≤ e1) (he1_hi : e1 ≤ min (p - e2) (M - e2 - 1))
    (hp1_len : p1_items.length = e1 - 1)
    (hms_sp : (p1_items : Multiset (ℕ × ℕ)) + (p3_items : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)))
    (hG1 : (p1_items.map (fun u => u.1 - 2)).sum + (p1_items.map Prod.snd).sum ≤
        p - (e1 + e2) + (t - (M - e2)) ∧
      2 * (p1_items.map (fun u => u.1 - 2)).sum + (p1_items.map Prod.snd).sum ≤
        p - (e1 + e2) + (t - (M - e2)) + c1)
    (hW_eq : 2 * (p1_items.map (fun u => u.1 - 2)).sum + (p1_items.map Prod.snd).sum = W)
    (hEx_max : e1 < min (p - e2) (M - e2 - 1) →
      ¬ ∃ p1 p3 : List (ℕ × ℕ), p1.length = e1 + 1 - 1 ∧
        (p1 : Multiset (ℕ × ℕ)) + (p3 : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) ∧
        (p1.map (fun u => u.1 - 2)).sum + (p1.map Prod.snd).sum ≤ p - (e1 + 1 + e2) + (t - (M - e2)) ∧
        2 * (p1.map (fun u => u.1 - 2)).sum + (p1.map Prod.snd).sum ≤ p - (e1 + 1 + e2) + (t - (M - e2)) + c1)
    (hW_max : W < 2 * (rest_other.map (fun u => u.1 - 2)).sum + (rest_other.map Prod.snd).sum →
      ¬ ∃ W' ≥ W + 1, ∃ p1 p3 : List (ℕ × ℕ), p1.length = e1 - 1 ∧
        (p1 : Multiset (ℕ × ℕ)) + (p3 : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) ∧
        ((p1.map (fun u => u.1 - 2)).sum + (p1.map Prod.snd).sum ≤ p - (e1 + e2) + (t - (M - e2)) ∧
         2 * (p1.map (fun u => u.1 - 2)).sum + (p1.map Prod.snd).sum ≤ p - (e1 + e2) + (t - (M - e2)) + c1) ∧
        2 * (p1.map (fun u => u.1 - 2)).sum + (p1.map Prod.snd).sum = W') :
    (let e3 := M - e2 - e1
    let R1 := q - (e2 + e3); let R2 := t - (M - e2)
    let P3 := (p3_items.map (fun u => u.1 - 2)).sum
    let P3_lp := (p3_items.map Prod.snd).sum
    P3 + P3_lp ≤ R1 + R2 ∧ 2 * P3 + P3_lp ≤ R1 + R2 + c1) := by
  let S_oth := (rest_other.map (fun u => u.1 - 2)).sum
  let base_lp := (rest_other.map Prod.snd).sum
  let e1_hi := min (p - e2) (M - e2 - 1)
  let e3 := M - e2 - e1
  let R0 := p - (e1 + e2); let R1 := q - (e2 + e3); let R2 := t - (M - e2)
  let P1 := (p1_items.map (fun u => u.1 - 2)).sum
  let P1_lp := (p1_items.map Prod.snd).sum
  let P3 := (p3_items.map (fun u => u.1 - 2)).sum
  let P3_lp := (p3_items.map Prod.snd).sum
  have hp3_len : p3_items.length = e3 - 1 := by
    have := congrArg Multiset.card hms_sp
    simp only [Multiset.card_add, Multiset.coe_card, hp1_len, hL_eq] at this
    clear * - this he1_lo he1_hi he_bounds; omega
  have hP_sum : P1 + P3 = S_oth := by
    have h1 := congrArg (fun m : Multiset (ℕ × ℕ) => (m.map (fun u => u.1 - 2)).sum) hms_sp
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h1; exact h1
  have hPlp_sum : P1_lp + P3_lp = base_lp := by
    have h1 := congrArg (fun m : Multiset (ℕ × ℕ) => (m.map Prod.snd).sum) hms_sp
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h1; exact h1
  have hR_sum : R0 + R1 + R2 = 2 * U_unlp + c1 + s := by
    dsimp only [R0, R1, R2, e3]; clear * - hpq hqt he2_eq he1_lo he1_hi he_bounds hR_tot; omega
  have hmem_p1 : ∀ u ∈ p1_items, u ∈ rest_other := fun u hu =>
    Multiset.mem_coe.mp (by rw [← hms_sp]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hu)))
  have hmem_p3 : ∀ u ∈ p3_items, u ∈ rest_other := fun u hu =>
    Multiset.mem_coe.mp (by rw [← hms_sp]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hu)))
  by_cases hswap : ∃ u ∈ p1_items, ∃ v ∈ p3_items, 2 * (u.1 - 2) + u.2 < 2 * (v.1 - 2) + v.2
  · rcases hswap with ⟨u, hu, v, hv, hlt_uv⟩
    rcases list_extract_mem hu with ⟨p1', hp1'_len, hp1_ms⟩
    rcases list_extract_mem hv with ⟨p3', _, hp3_ms⟩
    have hms_sw : ((v :: p1' : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) +
        ((u :: p3' : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) := by
      rw [← hms_sp, hp1_ms, hp3_ms]; simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    have hsum_p1_a : (p1'.map (fun x => x.1 - 2)).sum + (u.1 - 2) = P1 := by
      have := congrArg (fun m : Multiset (ℕ × ℕ) => (m.map (fun x => x.1 - 2)).sum) hp1_ms
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at this; omega
    have hsum_p1_l : (p1'.map Prod.snd).sum + u.2 = P1_lp := by
      have := congrArg (fun m : Multiset (ℕ × ℕ) => (m.map Prod.snd).sum) hp1_ms
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at this; omega
    have hW_sw : 2 * ((v :: p1').map (fun x => x.1 - 2)).sum + ((v :: p1').map Prod.snd).sum ≥ W + 1 := by
      simp only [List.map_cons, List.sum_cons]; clear * - hlt_uv hsum_p1_a hsum_p1_l hW_eq; omega
    have hW_lt_tot : W < 2 * S_oth + base_lp := by
      have hle : 2 * ((v :: p1').map (fun x => x.1 - 2)).sum + ((v :: p1').map Prod.snd).sum ≤
          2 * S_oth + base_lp := by
        have h1 := congrArg (fun m : Multiset (ℕ × ℕ) => (m.map (fun x => x.1 - 2)).sum) hms_sw
        have h2 := congrArg (fun m : Multiset (ℕ × ℕ) => (m.map Prod.snd).sum) hms_sw
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h1 h2
        clear * - h1 h2; omega
      clear * - hW_sw hle; omega
    have hfail_sw : ¬ (((v :: p1').map (fun x => x.1 - 2)).sum + ((v :: p1').map Prod.snd).sum ≤ R0 + R2 ∧
        2 * ((v :: p1').map (fun x => x.1 - 2)).sum + ((v :: p1').map Prod.snd).sum ≤ R0 + R2 + c1) :=
      fun hg_sw => hW_max hW_lt_tot ⟨_, hW_sw, v :: p1', u :: p3', by simp; clear * - hp1'_len hp1_len; omega, hms_sw, hg_sw, rfl⟩
    simp only [List.map_cons, List.sum_cons] at hfail_sw
    have hdv := hdom v (hmem_p3 v hv)
    clear * - hU hc1 hS_eq hs_eq hP_sum hPlp_sum hR_sum hG1 hfail_sw hsum_p1_a hsum_p1_l hdv
    omega
  · push Not at hswap
    by_cases he1_lt : e1 < e1_hi
    · have hp3_ne : p3_items ≠ [] := List.ne_nil_of_length_pos (by clear * - hp3_len he1_lt he_bounds; omega)
      have hadd_fail : ∀ v ∈ p3_items,
          P1 + (v.1 - 2) + (P1_lp + v.2) > p - (e1 + 1 + e2) + R2 ∨
          2 * (P1 + (v.1 - 2)) + (P1_lp + v.2) > p - (e1 + 1 + e2) + R2 + c1 := by
        intro v hv
        rcases list_extract_mem hv with ⟨p3', _, hp3_ms⟩
        have hms_add : ((v :: p1_items : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) +
            (p3' : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) := by
          rw [← hms_sp, hp3_ms]; simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
        have hnf := hEx_max he1_lt
        have hnf' : ¬ (((v :: p1_items).map (fun x => x.1 - 2)).sum + ((v :: p1_items).map Prod.snd).sum ≤
            p - (e1 + 1 + e2) + R2 ∧
            2 * ((v :: p1_items).map (fun x => x.1 - 2)).sum + ((v :: p1_items).map Prod.snd).sum ≤
            p - (e1 + 1 + e2) + R2 + c1) := fun hg =>
          hnf ⟨v :: p1_items, p3', by simp [hp1_len]; clear * - he1_lo he_bounds; omega, hms_add, hg⟩
        simp only [List.map_cons, List.sum_cons] at hnf'; clear * - hnf'; omega
      have hR0_drop : p - (e1 + 1 + e2) + 1 = R0 := by dsimp only [R0]; clear * - he1_lt he_bounds; omega
      by_cases hgood_v : 1 ≤ R2 ∨ ∃ v ∈ p3_items, 2 * (v.1 - 2) + v.2 ≤ 2 * eb_sh + lp_fr
      · rcases hgood_v with hR2_pos | ⟨v, hv, hdv2⟩
        · rcases List.exists_mem_of_ne_nil p3_items hp3_ne with ⟨v, hv⟩
          have hf := hadd_fail v hv; have hdv := hdom v (hmem_p3 v hv)
          clear * - hU hc1 hS_eq hs_eq hP_sum hPlp_sum hR_sum hG1 hf hR0_drop hR2_pos hdv; omega
        · have hf := hadd_fail v hv; have hdv := hdom v (hmem_p3 v hv)
          clear * - hU hc1 hS_eq hs_eq hP_sum hPlp_sum hR_sum hG1 hf hR0_drop hdv hdv2; omega
      · exfalso
        push Not at hgood_v
        rcases hgood_v with ⟨hR2_0, hall_p3⟩
        have ht_eq : t = M - e2 := by dsimp only [R2] at hR2_0; clear * - hR2_0 he2_eq hpq hqt; omega
        have hex_a0 : ∃ u0 ∈ rest_other, u0.1 = 2 := by
          by_contra hall3; push Not at hall3
          have hS_ge_L : rest_other.length ≤ S_oth := by
            have hge1 : ∀ u ∈ rest_other, 1 ≤ u.1 - 2 := fun u hu => by
              have h2 := hrest_ge2 u hu; have hne := hall3 u hu; omega
            have haux : ∀ l : List (ℕ × ℕ), (∀ u ∈ l, 1 ≤ u.1 - 2) → l.length ≤ (l.map (fun u => u.1 - 2)).sum := by
              intro l hl; induction l with
              | nil => simp
              | cons a tl iht =>
                simp only [List.length_cons, List.map_cons, List.sum_cons]
                have ha := hl a (by simp)
                have htl := iht (fun u hu => hl u (List.mem_cons_of_mem _ hu)); omega
            exact haux rest_other hge1
          have hR01_le : R0 + R1 + 3 * e2 ≤ M := by
            dsimp only [R0, R1, e3]; clear * - hpq hqt ht_eq he2_eq he1_lo he1_hi he_bounds; omega
          clear * - hU hc1 hS_eq hs_eq hs1 hR_sum hR2_0 hR01_le hS_ge_L hL_eq he2_eq; omega
        rcases hex_a0 with ⟨u0, hu0, hu0_2⟩
        have hu0_dom := hdom u0 hu0
        have hu0_key : 2 * (u0.1 - 2) + u0.2 ≤ 2 * eb_sh + lp_fr := by rw [hu0_2] at hu0_dom ⊢; omega
        have hu0_in : u0 ∈ p1_items ∨ u0 ∈ p3_items := by
          have hm : u0 ∈ (p1_items : Multiset (ℕ × ℕ)) + (p3_items : Multiset (ℕ × ℕ)) := by
            rw [hms_sp]; exact Multiset.mem_coe.mpr hu0
          rcases Multiset.mem_add.mp hm with h | h
          · exact Or.inl (Multiset.mem_coe.mp h)
          · exact Or.inr (Multiset.mem_coe.mp h)
        rcases hu0_in with hu0_p1 | hu0_p3
        · rcases List.exists_mem_of_ne_nil p3_items hp3_ne with ⟨v, hv⟩
          have h1 := hswap u0 hu0_p1 v hv; have h2 := hall_p3 v hv; clear * - h1 h2 hu0_key; omega
        · have h2 := hall_p3 u0 hu0_p3; clear * - h2 hu0_key; omega
    · have he_end : e1 = M - e2 - 1 ∨ e1 = p - e2 := by
        dsimp only [e1_hi] at he1_lt; clear * - he1_hi he1_lt; omega
      rcases he_end with hfull | hR0_0
      · have hp3_0 : p3_items = [] := List.eq_nil_of_length_eq_zero (by clear * - hp3_len hfull; omega)
        simp [hp3_0]
      · have hR0_zero : R0 = 0 := by dsimp only [R0]; clear * - hR0_0; omega
        clear * - hR0_zero hR_sum hS_eq hs_eq hP_sum hPlp_sum; omega

private lemma s2b_find_Wlp0 {p q t s U_unlp c1 M e2 eb_sh lp_fr : ℕ}
    {rest_other : List (ℕ × ℕ)}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hU : 1 ≤ U_unlp) (hc1 : 1 ≤ c1)
    (hM_ge3 : 3 ≤ M) (hM_lt : M < p + q - 1)
    (he2_eq : e2 = max 1 (M - t))
    (hL_eq : rest_other.length = M - 2 - e2)
    (hrest_ge2 : ∀ u ∈ rest_other, 2 ≤ u.1)
    (hS_eq : (rest_other.map (fun u => u.1 - 2)).sum + eb_sh = U_unlp + c1)
    (hs_eq : (rest_other.map Prod.snd).sum + lp_fr = s) (hs1 : 1 ≤ s)
    (hR_tot : p + q + t = 2 * M + 2 * U_unlp + c1 + s)
    (heb_lp_pos : 1 ≤ eb_sh + lp_fr)
    (hdom : ∀ u ∈ rest_other,
      (u.1 - 2) + u.2 ≤ eb_sh + lp_fr + 1 ∧
      (u.1 - 2) + u.2 ≤ 2 * eb_sh + lp_fr ∧
      2 * (u.1 - 2) + u.2 ≤ 2 * eb_sh + lp_fr + 1) :
    ∃ (e1 e3 : ℕ) (p1_items p3_items : List (ℕ × ℕ)),
      1 ≤ e1 ∧ 1 ≤ e3 ∧ e1 + e2 + e3 = M ∧
      e1 + e2 ≤ p ∧ e2 + e3 ≤ q ∧ e1 + e3 ≤ t ∧
      p1_items.length = e1 - 1 ∧ p3_items.length = e3 - 1 ∧
      (p1_items : Multiset (ℕ × ℕ)) + (p3_items : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) ∧
      (let R0 := p - (e1 + e2); let R1 := q - (e2 + e3); let R2 := t - (e1 + e3)
       let P1 := (p1_items.map (fun u => u.1 - 2)).sum
       let P1_lp := (p1_items.map Prod.snd).sum
       let P3 := (p3_items.map (fun u => u.1 - 2)).sum
       let P3_lp := (p3_items.map Prod.snd).sum
       P1_lp ≤ R0 + R2 ∧ P1 + P1_lp ≤ R0 + R2 ∧ 2 * P1 + P1_lp ≤ R0 + R2 + c1 ∧
       P3_lp ≤ R1 + R2 ∧ P3 + P3_lp ≤ R1 + R2 ∧ 2 * P3 + P3_lp ≤ R1 + R2 + c1) := by
  let S_oth := (rest_other.map (fun u => u.1 - 2)).sum
  let base_lp := (rest_other.map Prod.snd).sum
  let e1_lo := max 1 (M - q)
  let e1_hi := min (p - e2) (M - e2 - 1)
  have he_bounds : 1 ≤ e1_lo ∧ e1_lo ≤ e1_hi ∧ e1_hi ≤ M - e2 - 1 ∧ e1_hi + e2 ≤ p := by
    clear * - hp2 hpq hqt hU hc1 hM_ge3 hM_lt he2_eq hs1 hR_tot; omega
  let R2 := t - (M - e2)
  let Good1 (e1 : ℕ) (p1 : List (ℕ × ℕ)) : Prop :=
    let P1 := (p1.map (fun u => u.1 - 2)).sum
    let P1_lp := (p1.map Prod.snd).sum
    let R0 := p - (e1 + e2)
    P1 + P1_lp ≤ R0 + R2 ∧ 2 * P1 + P1_lp ≤ R0 + R2 + c1
  let ExGood1 (e1 : ℕ) : Prop :=
    ∃ p1 p3 : List (ℕ × ℕ), p1.length = e1 - 1 ∧
      (p1 : Multiset (ℕ × ℕ)) + (p3 : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) ∧
      Good1 e1 p1
  have hEx_lo : ExGood1 e1_lo := by
    refine ⟨rest_other.take (e1_lo - 1), rest_other.drop (e1_lo - 1),
      by simp [hL_eq]; clear * - he_bounds; omega,
      by rw [← multiset_coe_append_eq, List.take_append_drop], ?_⟩
    dsimp only [Good1]
    by_cases h1 : e1_lo = 1
    · simp [h1]
    · have hmq : e1_lo = M - q := by dsimp only [e1_lo] at h1 ⊢; omega
      have hR02 : p - (e1_lo + e2) + R2 = 2 * U_unlp + c1 + s := by
        dsimp only [R2]; clear * - hmq hR_tot he_bounds he2_eq hM_ge3 hM_lt hp2 hpq hqt; omega
      have hP1_le : ((rest_other.take (e1_lo - 1)).map (fun u => u.1 - 2)).sum ≤ S_oth := by
        have hsp := congrArg (fun l => (l.map (fun u => u.1 - 2)).sum) (List.take_append_drop (e1_lo - 1) rest_other)
        simp only [List.map_append, List.sum_append] at hsp; omega
      have hPlp_le : ((rest_other.take (e1_lo - 1)).map Prod.snd).sum ≤ base_lp := by
        have hsp := congrArg (fun l => (l.map Prod.snd).sum) (List.take_append_drop (e1_lo - 1) rest_other)
        simp only [List.map_append, List.sum_append] at hsp; omega
      clear * - hR02 hP1_le hPlp_le hS_eq hs_eq; omega
  rcases nat_exists_max_in ExGood1 he_bounds.2.1 hEx_lo with ⟨e1, he1_lo, he1_hi, hEx_e1, hEx_max⟩
  let HasW (W : ℕ) : Prop :=
    ∃ p1 p3 : List (ℕ × ℕ), p1.length = e1 - 1 ∧
      (p1 : Multiset (ℕ × ℕ)) + (p3 : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) ∧
      Good1 e1 p1 ∧ 2 * (p1.map (fun u => u.1 - 2)).sum + (p1.map Prod.snd).sum = W
  let HasGe (W : ℕ) : Prop := ∃ W' ≥ W, HasW W'
  have hGe0 : HasGe 0 := by
    rcases hEx_e1 with ⟨p1, p3, hl, hms, hg⟩
    exact ⟨_, Nat.zero_le _, p1, p3, hl, hms, hg, rfl⟩
  rcases nat_exists_max_in HasGe (Nat.zero_le (2 * S_oth + base_lp)) hGe0 with
    ⟨W, _, _, ⟨W', hW'_ge, p1_items, p3_items, hp1_len, hms_sp, hG1, hW'_eq⟩, hW_max⟩
  have hW_eq : W' = W := by
    by_contra hne
    have hlt : W < 2 * S_oth + base_lp := by
      have hle : W' ≤ 2 * S_oth + base_lp := by
        have h1 := congrArg (fun m : Multiset (ℕ × ℕ) => (m.map (fun u => u.1 - 2)).sum) hms_sp
        have h2 := congrArg (fun m : Multiset (ℕ × ℕ) => (m.map Prod.snd).sum) hms_sp
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h1 h2
        clear * - h1 h2 hW'_eq; omega
      clear * - hW'_ge hne hle; omega
    exact hW_max hlt ⟨W', by clear * - hW'_ge hne; omega, p1_items, p3_items, hp1_len, hms_sp, hG1, hW'_eq⟩
  rw [hW_eq] at hW'_eq
  have _ := heb_lp_pos
  have hG3 := s2b_find_Wlp0_G3 hpq hqt hU hc1 hM_ge3 hM_lt he2_eq hL_eq hrest_ge2 hS_eq hs_eq hs1 hR_tot
    hdom he_bounds he1_lo he1_hi hp1_len hms_sp hG1 hW'_eq hEx_max hW_max
  let e3 := M - e2 - e1
  have hp3_len : p3_items.length = e3 - 1 := by
    have := congrArg Multiset.card hms_sp
    simp only [Multiset.card_add, Multiset.coe_card, hp1_len, hL_eq] at this
    clear * - this he1_lo he1_hi he_bounds; omega
  have he13 : e1 + e3 = M - e2 := by dsimp only [e3]; clear * - he1_lo he1_hi he_bounds; omega
  refine ⟨e1, e3, p1_items, p3_items, by clear * - he1_lo he_bounds; omega,
    by dsimp only [e3]; clear * - he1_hi he_bounds; omega,
    by dsimp only [e3]; clear * - he1_lo he1_hi he_bounds; omega,
    by clear * - he1_hi he_bounds; omega,
    by dsimp only [e3]; clear * - he1_lo he_bounds; omega,
    by rw [he13]; clear * - hp2 hpq hqt hM_ge3 hM_lt he2_eq; omega,
    hp1_len, hp3_len, hms_sp, ?_⟩
  dsimp only [Good1, R2] at hG1
  rw [he13]
  refine ⟨by clear * - hG1; omega, hG1.1, hG1.2, by clear * - hG3; omega, hG3.1, hG3.2⟩

private def S2bBaseLp0Goal (p q t U_unlp c1 W_lp M e2 lp_fr : ℕ) (rest_other : List (ℕ × ℕ)) : Prop :=
  ∃ (e1' e3' w0' w1' w2' : ℕ) (p1_items p3_items : List (ℕ × ℕ)),
    1 ≤ e1' ∧ 1 ≤ e3' ∧ e1' + e2 + e3' = M ∧ w0' + w1' + w2' = W_lp ∧
    3 * w0' ≤ p - (e1' + e2) ∧ 3 * w1' ≤ q - (e2 + e3') ∧ 3 * w2' ≤ t - (e1' + e3') ∧
    e1' + e2 ≤ p ∧ e2 + e3' ≤ q ∧ e1' + e3' ≤ t ∧
    p1_items.length = e1' - 1 ∧ p3_items.length = e3' - 1 ∧
    (p1_items : Multiset (ℕ × ℕ)) + (p3_items : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) ∧
    (let rr0 := p - (e1' + e2) - 3 * w0'
     let rr1 := q - (e2 + e3') - 3 * w1'
     let rr2 := t - (e1' + e3') - 3 * w2'
     let P1' := (p1_items.map (fun u => u.1 - 2)).sum
     let P3' := (p3_items.map (fun u => u.1 - 2)).sum
     P1' ≤ rr0 + rr2 + w0' + w2' ∧ 2 * P1' ≤ rr0 + rr2 + c1 + 2 * (w0' + w2') ∧
     P3' ≤ rr1 + rr2 + w1' + w2' ∧ 2 * P3' ≤ rr1 + rr2 + c1 + 2 * (w1' + w2') ∧
     P1' ≤ w0' + w2' + U_unlp + c1 ∧ P3' ≤ w1' + w2' + U_unlp + c1 ∧
     (1 ≤ lp_fr ∨ 2 ≤ c1 ∨ ¬ (rr0 % 2 = 1 ∧ rr1 % 2 = 1 ∧ rr2 % 2 = 1)))

private lemma s2b_baselp0_build_of_P1 {p q t U_unlp c1 W_lp M e2 lp_fr e1 w0 w1 w2 P1 : ℕ}
    {rest_other S3 S2 : List (ℕ × ℕ)}
    (_hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (_hM4 : 4 ≤ M) (_hM_lt : M < p + q - 1)
    (he2_eq : e2 = max 1 (M - t)) (hL_eq : rest_other.length = M - 2 - e2)
    (hS3_all : ∀ u ∈ S3, u.1 = 3) (hS2_all : ∀ u ∈ S2, u.1 = 2)
    (hS32_ms : (S3 : Multiset (ℕ × ℕ)) + (S2 : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)))
    (hS32_len : S3.length + S2.length = rest_other.length)
    (he_bounds : 1 ≤ max 1 (M - q) ∧ max 1 (M - q) ≤ min (p - e2) (M - e2 - 1) ∧
      min (p - e2) (M - e2 - 1) ≤ M - e2 - 1 ∧ min (p - e2) (M - e2 - 1) + e2 ≤ p)
    (hlo : max 1 (M - q) ≤ e1) (hhi : e1 ≤ min (p - e2) (M - e2 - 1))
    (hw : w0 + w1 + w2 = W_lp)
    (h30 : 3 * w0 ≤ p - (e1 + e2)) (h31 : 3 * w1 ≤ q - (e2 + (M - e2 - e1)))
    (h32 : 3 * w2 ≤ t - (e1 + (M - e2 - e1)))
    (hP1_S3 : P1 ≤ S3.length) (hP1_k : P1 ≤ e1 - 1) (hk_S2 : (e1 - 1) - P1 ≤ S2.length)
    (hcond : let rr0 := p - (e1 + e2) - 3 * w0
       let rr1 := q - (e2 + (M - e2 - e1)) - 3 * w1
       let rr2 := t - (e1 + (M - e2 - e1)) - 3 * w2
       let P3 := S3.length - P1
       P1 ≤ rr0 + rr2 + w0 + w2 ∧ 2 * P1 ≤ rr0 + rr2 + c1 + 2 * (w0 + w2) ∧
       P3 ≤ rr1 + rr2 + w1 + w2 ∧ 2 * P3 ≤ rr1 + rr2 + c1 + 2 * (w1 + w2) ∧
       P1 ≤ w0 + w2 + U_unlp + c1 ∧ P3 ≤ w1 + w2 + U_unlp + c1 ∧
       (1 ≤ lp_fr ∨ 2 ≤ c1 ∨ ¬ (rr0 % 2 = 1 ∧ rr1 % 2 = 1 ∧ rr2 % 2 = 1))) :
    S2bBaseLp0Goal p q t U_unlp c1 W_lp M e2 lp_fr rest_other := by
  let e3 := M - e2 - e1
  let p1 := S3.take P1 ++ S2.take ((e1 - 1) - P1)
  let p3 := S3.drop P1 ++ S2.drop ((e1 - 1) - P1)
  have h3 : ∀ l : List (ℕ × ℕ), (∀ u ∈ l, u.1 = 3) → (l.map (fun u => u.1 - 2)).sum = l.length := by
    intro l hl; induction l with | nil => simp | cons a tl iht =>
      simp [hl a (by simp), iht (fun u hu => hl u (List.mem_cons_of_mem _ hu))]; omega
  have h2 : ∀ l : List (ℕ × ℕ), (∀ u ∈ l, u.1 = 2) → (l.map (fun u => u.1 - 2)).sum = 0 := by
    intro l hl; induction l with | nil => simp | cons a tl iht =>
      simp [hl a (by simp), iht (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
  have hp1_S : (p1.map (fun u => u.1 - 2)).sum = P1 := by
    simp only [p1, List.map_append, List.sum_append]
    rw [h3 _ (fun u hu => hS3_all u (List.mem_of_mem_take hu)),
        h2 _ (fun u hu => hS2_all u (List.mem_of_mem_take hu))]
    simp [hP1_S3]
  have hp3_S : (p3.map (fun u => u.1 - 2)).sum = S3.length - P1 := by
    simp only [p3, List.map_append, List.sum_append]
    rw [h3 _ (fun u hu => hS3_all u (List.mem_of_mem_drop hu)),
        h2 _ (fun u hu => hS2_all u (List.mem_of_mem_drop hu))]
    simp
  refine ⟨e1, e3, w0, w1, w2, p1, p3, by clear * - hlo he_bounds; omega, by clear * - hhi he_bounds; omega,
    by dsimp only [e3]; clear * - hlo hhi he_bounds; omega, hw, h30, h31, h32,
    by clear * - hhi he_bounds; omega, by dsimp only [e3]; clear * - hlo he_bounds; omega,
    by dsimp only [e3]; clear * - he2_eq hpq hqt hlo hhi he_bounds; omega,
    by simp [p1]; clear * - hP1_S3 hP1_k hk_S2; omega,
    by simp [p3]; clear * - hS32_len hL_eq hP1_S3 hP1_k hk_S2 hlo hhi he_bounds; omega, ?_, ?_⟩
  · rw [← hS32_ms]; simp only [p1, p3, multiset_coe_append_eq]
    have h1 : (S3.take P1 : Multiset (ℕ × ℕ)) + (S3.drop P1 : Multiset (ℕ × ℕ)) = (S3 : Multiset (ℕ × ℕ)) := by
      rw [← multiset_coe_append_eq, List.take_append_drop]
    have h2' : (S2.take ((e1 - 1) - P1) : Multiset (ℕ × ℕ)) +
        (S2.drop ((e1 - 1) - P1) : Multiset (ℕ × ℕ)) = (S2 : Multiset (ℕ × ℕ)) := by
      rw [← multiset_coe_append_eq, List.take_append_drop]
    rw [← h1, ← h2']; abel
  · simpa [hp1_S, hp3_S, e3] using hcond

private lemma min3_cases (a b c : ℕ) : min a (min b c) = a ∨ min a (min b c) = b ∨ min a (min b c) = c := by
  rcases min_choice a (min b c) with h | h
  · exact Or.inl h
  · rcases min_choice b c with h' | h'
    · exact Or.inr (Or.inl (h.trans h'))
    · exact Or.inr (Or.inr (h.trans h'))

private lemma s2b_e_bounds_arith {p q t M e2 e1 : ℕ}
    (he2_eq : e2 = max 1 (M - t))
    (he_bounds : 1 ≤ max 1 (M - q) ∧ max 1 (M - q) ≤ min (p - e2) (M - e2 - 1) ∧
      min (p - e2) (M - e2 - 1) ≤ M - e2 - 1 ∧ min (p - e2) (M - e2 - 1) + e2 ≤ p)
    (hlo : max 1 (M - q) ≤ e1) (hhi : e1 ≤ min (p - e2) (M - e2 - 1)) :
    1 ≤ e1 ∧ 1 ≤ e2 ∧ e1 + e2 ≤ p ∧ e1 + e2 + 1 ≤ M ∧
    e2 + (M - e2 - e1) ≤ q ∧ e1 + (M - e2 - e1) = M - e2 ∧ M - e2 ≤ t ∧
    (p - (e1 + e2)) + (q - (e2 + (M - e2 - e1))) + (t - (M - e2)) + 2 * M = p + q + t := by
  have h1 : 1 ≤ e1 := le_trans he_bounds.1 hlo
  have h2 : 1 ≤ e2 := by rw [he2_eq]; exact le_max_left _ _
  have h4 : e1 ≤ M - e2 - 1 := le_trans hhi (min_le_right _ _)
  have h5 : e1 + e2 ≤ p := by have := he_bounds.2.2.2; clear * - hhi this; omega
  have h6 : M - q ≤ e1 := le_trans (le_max_right _ _) hlo
  have h7 : M - t ≤ e2 := by rw [he2_eq]; exact le_max_right _ _
  have h8 : e2 ≤ M := by clear * - h4 h1; omega
  have h9 : e1 + e2 + 1 ≤ M := by clear * - h4 h8 h1; omega
  have h10 : e2 + (M - e2 - e1) ≤ q := by clear * - h6 h9; omega
  have h11 : e1 + (M - e2 - e1) = M - e2 := by clear * - h9; omega
  have h12 : M - e2 ≤ t := by clear * - h7 h8; omega
  refine ⟨h1, h2, h5, h9, h10, h11, h12, ?_⟩
  clear * - h5 h9 h10 h12; omega

private lemma s2b_baselp0_finish_odd {p q t U_unlp c1 W_lp M e2 eb_sh lp_fr e1 w0 w1 w2 rr0 rr1 rr2 U0 U1 : ℕ}
    {rest_other S3 S2 : List (ℕ × ℕ)}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hU : 1 ≤ U_unlp) (hc1 : 1 ≤ c1)
    (hW_pos : 1 ≤ W_lp) (hM4 : 4 ≤ M) (hM_lt : M < p + q - 1)
    (he2_eq : e2 = max 1 (M - t)) (hL_eq : rest_other.length = M - 2 - e2)
    (hS3_all : ∀ u ∈ S3, u.1 = 3) (hS2_all : ∀ u ∈ S2, u.1 = 2)
    (hS3_len : S3.length = (rest_other.map (fun u => u.1 - 2)).sum)
    (hS32_ms : (S3 : Multiset (ℕ × ℕ)) + (S2 : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)))
    (hS32_len : S3.length + S2.length = rest_other.length)
    (hS_eq : (rest_other.map (fun u => u.1 - 2)).sum + eb_sh = W_lp + U_unlp + c1)
    (he_bounds : 1 ≤ max 1 (M - q) ∧ max 1 (M - q) ≤ min (p - e2) (M - e2 - 1) ∧
      min (p - e2) (M - e2 - 1) ≤ M - e2 - 1 ∧ min (p - e2) (M - e2 - 1) + e2 ≤ p)
    (hlo : max 1 (M - q) ≤ e1) (hhi : e1 ≤ min (p - e2) (M - e2 - 1))
    (hw : w0 + w1 + w2 = W_lp)
    (h30 : 3 * w0 ≤ p - (e1 + e2)) (h31 : 3 * w1 ≤ q - (e2 + (M - e2 - e1)))
    (h32 : 3 * w2 ≤ t - (e1 + (M - e2 - e1)))
    (hrr0 : rr0 = p - (e1 + e2) - 3 * w0)
    (hrr1 : rr1 = q - (e2 + (M - e2 - e1)) - 3 * w1)
    (hrr2 : rr2 = t - (e1 + (M - e2 - e1)) - 3 * w2)
    (hU0 : U0 = min (rr0 + rr2 + w0 + w2) (min ((rr0 + rr2 + c1 + 2 * (w0 + w2)) / 2) (w0 + w2 + U_unlp + c1)))
    (hU1 : U1 = min (rr1 + rr2 + w1 + w2) (min ((rr1 + rr2 + c1 + 2 * (w1 + w2)) / 2) (w1 + w2 + U_unlp + c1)))
    (hL : S3.length ≤ (e1 - 1) + U1) (hR : e1 - 1 ≤ S2.length + U0)
    (heb : 1 ≤ e1 ∧ 1 ≤ e2 ∧ e1 + e2 ≤ p ∧ e1 + e2 + 1 ≤ M ∧ e2 + (M - e2 - e1) ≤ q ∧
      e1 + (M - e2 - e1) = M - e2 ∧ M - e2 ≤ t ∧
      (p - (e1 + e2)) + (q - (e2 + (M - e2 - e1))) + (t - (M - e2)) + 2 * M = p + q + t)
    (hrr_sum : rr0 + rr1 + rr2 = 2 * U_unlp + c1 + lp_fr)
    (hU01 : S3.length ≤ U0 + U1)
    (hodd : lp_fr < 1 ∧ c1 < 2 ∧ rr0 % 2 = 1 ∧ rr1 % 2 = 1 ∧ rr2 % 2 = 1) :
    S2bBaseLp0Goal p q t U_unlp c1 W_lp M e2 lp_fr rest_other := by
  rcases hodd with ⟨hlp_0, hc1_lt, hodd0, hodd1, hodd2⟩
  have hlp_eq0 : lp_fr = 0 := by clear * - hlp_0; omega
  have hc1_1 : c1 = 1 := by clear * - hc1 hc1_lt; omega
  have hrr_pos : 1 ≤ rr0 ∧ 1 ≤ rr1 ∧ 1 ≤ rr2 := by clear * - hodd0 hodd1 hodd2; omega
  have hrr_sum1 : rr0 + rr1 + rr2 = 2 * U_unlp + 1 := by clear * - hrr_sum hc1_1 hlp_eq0; omega
  have he1_lt_p : e1 < p - e2 := by clear * - hrr0 hrr_pos; omega
  have he1_gt_Mq : M - q < e1 := by
    have h1 : 1 ≤ q - (e2 + (M - e2 - e1)) := by clear * - hrr1 hrr_pos; omega
    have hM : e1 + e2 + 1 ≤ M := heb.2.2.2.1
    have h1e : 1 ≤ e1 := heb.1
    clear * - h1 hM h1e; omega
  have he2_1 : e2 = 1 := by
    have hlt_t : M - e2 < t := by rw [heb.2.2.2.2.2.1] at hrr2; clear * - hrr2 hrr_pos; omega
    have hM : e1 + e2 + 1 ≤ M := heb.2.2.2.1
    clear * - hlt_t he2_eq hM; omega
  have hU0_eq : U0 = (rr0 + rr2 + 1 + 2 * (w0 + w2)) / 2 := by
    rw [hU0, hc1_1]
    rw [min_eq_right (le_trans (min_le_left _ _) (by clear * - hrr_pos; omega)),
        min_eq_left (by clear * - hrr_pos hrr_sum1; omega)]
  have hU1_eq : U1 = (rr1 + rr2 + 1 + 2 * (w1 + w2)) / 2 := by
    rw [hU1, hc1_1]
    rw [min_eq_right (le_trans (min_le_left _ _) (by clear * - hrr_pos; omega)),
        min_eq_left (by clear * - hrr_pos hrr_sum1; omega)]
  by_cases hup : e1 < min (p - e2) (M - e2 - 1) ∧ e1 ≤ S2.length + U0
  · have hupM : e1 + 1 + e2 ≤ M := by have := hup.1; clear * - this heb; omega
    have h30' : 3 * w0 ≤ p - (e1 + 1 + e2) := by clear * - hrr0 hrr_pos h30; omega
    have h31' : 3 * w1 ≤ q - (e2 + (M - e2 - (e1 + 1))) := by clear * - h31 hupM heb; omega
    have h32' : 3 * w2 ≤ t - (e1 + 1 + (M - e2 - (e1 + 1))) := by convert h32 using 2; clear * - hupM heb; omega
    have hrr0' : p - (e1 + 1 + e2) - 3 * w0 = rr0 - 1 := by clear * - hrr0 hrr_pos h30; omega
    have hrr1' : q - (e2 + (M - e2 - (e1 + 1))) - 3 * w1 = rr1 + 1 := by clear * - hrr1 h31 hupM heb; omega
    have hrr2' : t - (e1 + 1 + (M - e2 - (e1 + 1))) - 3 * w2 = rr2 := by
      rw [hrr2]; congr 2; clear * - hupM heb; omega
    obtain ⟨P1, hP1⟩ : ∃ x, x = min (min e1 S3.length) U0 := ⟨_, rfl⟩
    refine s2b_baselp0_build_of_P1 (P1 := P1) hp2 hpq hqt hM4 hM_lt he2_eq hL_eq hS3_all hS2_all hS32_ms hS32_len
      he_bounds (by clear * - hlo; omega) (by clear * - hup; omega) hw h30' h31' h32'
      (by clear * - hP1; omega) (by clear * - hP1; omega)
      (by clear * - hP1 hup hupM hS32_len hL_eq heb; omega) ?_
    rw [hrr0', hrr1', hrr2', hc1_1]
    have hP1_U0 : P1 ≤ U0 := by clear * - hP1; omega
    have hP3_U1 : S3.length - P1 ≤ U1 + 1 := by clear * - hP1 hL hU01; omega
    refine ⟨by clear * - hP1_U0 hU0_eq hodd0 hodd2 hrr_pos; omega,
      by clear * - hP1_U0 hU0_eq hodd0 hodd2 hrr_pos; omega,
      by clear * - hP3_U1 hU1_eq hodd1 hodd2 hrr_pos; omega,
      by clear * - hP3_U1 hU1_eq hodd1 hodd2 hrr_pos; omega,
      by clear * - hP1_U0 hU0_eq hrr_sum1 hrr_pos; omega,
      by clear * - hP3_U1 hU1_eq hrr_sum1 hrr_pos hodd1 hodd2; omega,
      Or.inr (Or.inr (by clear * - hodd0 hrr_pos; omega))⟩
  · have hdn : max 1 (M - q) < e1 ∧ S3.length ≤ (e1 - 2) + U1 := by
      have he1_gt_lo : max 1 (M - q) < e1 := by
        by_contra hle; have heq : e1 = max 1 (M - q) := by clear * - hlo hle; omega
        have h1 : max 1 (M - q) = 1 := by clear * - he1_gt_Mq heq; omega
        have hlt_hi : e1 < min (p - e2) (M - e2 - 1) := by clear * - hM4 he2_1 he1_lt_p heq h1; omega
        have hU0_pos : 1 ≤ U0 := by rw [hU0_eq]; clear * - hrr_pos; omega
        exact hup ⟨hlt_hi, by clear * - heq h1 hU0_pos; omega⟩
      refine ⟨he1_gt_lo, ?_⟩
      by_cases hlt_hi : e1 < min (p - e2) (M - e2 - 1)
      · have hR_eq : e1 - 1 = S2.length + U0 := by clear * - hR hup hlt_hi heb; omega
        by_contra hfail
        have htight : S2.length = 0 ∧ eb_sh = 0 ∧ rr2 = 1 ∧ w2 = 0 ∧ U0 + U1 = S3.length := by
          clear * - hU hc1_1 hW_pos hS_eq hS3_len hw hrr_sum1 hodd0 hodd1 hodd2 hrr_pos hR_eq hfail hU0_eq hU1_eq; omega
        have hM_eq : M = S3.length + 3 := by clear * - hM4 hS32_len hL_eq he2_1 htight; omega
        have ht_eq : t = S3.length + 3 := by rw [heb.2.2.2.2.2.1] at hrr2; clear * - hrr2 htight hM_eq he2_1 heb; omega
        have hpq_le : p + q ≤ 2 * t := by clear * - hpq hqt; omega
        have hp_eq : p = e1 + 1 + 3 * w0 + rr0 := by clear * - hrr0 h30 heb he2_1; omega
        have hq_eq : q = (M - 1 - e1) + 1 + 3 * w1 + rr1 := by clear * - hrr1 h31 heb he2_1; omega
        clear * - hpq hqt hU hc1_1 hW_pos hS_eq hS3_len hw hrr_sum1 hodd0 hodd1 hodd2 hrr_pos
          hR_eq htight hM_eq ht_eq hpq_le hp_eq hq_eq hU0_eq hU1_eq; omega
      · have he1_eq_hi : e1 = M - e2 - 1 := by clear * - hlt_hi hhi he1_lt_p; omega
        have hk_eq : e1 - 1 = S3.length + S2.length := by clear * - he1_eq_hi hS32_len hL_eq hM4 he2_1; omega
        have hU1_pos : 1 ≤ U1 := by rw [hU1_eq]; clear * - hrr_pos; omega
        clear * - hk_eq hU1_pos hM4 he1_gt_lo heb; omega
    have h2e : 2 ≤ e1 := by have := hdn.1; clear * - this; omega
    have h30' : 3 * w0 ≤ p - (e1 - 1 + e2) := by clear * - h30 h2e heb; omega
    have h31' : 3 * w1 ≤ q - (e2 + (M - e2 - (e1 - 1))) := by clear * - hrr1 h31 hrr_pos h2e heb; omega
    have h32' : 3 * w2 ≤ t - (e1 - 1 + (M - e2 - (e1 - 1))) := by convert h32 using 2; clear * - h2e heb; omega
    have hrr0' : p - (e1 - 1 + e2) - 3 * w0 = rr0 + 1 := by clear * - hrr0 h30 h2e heb; omega
    have hrr1' : q - (e2 + (M - e2 - (e1 - 1))) - 3 * w1 = rr1 - 1 := by clear * - hrr1 h31 hrr_pos h2e heb; omega
    have hrr2' : t - (e1 - 1 + (M - e2 - (e1 - 1))) - 3 * w2 = rr2 := by
      rw [hrr2]; congr 2; clear * - h2e heb; omega
    obtain ⟨P1, hP1⟩ : ∃ x, x = min (min (e1 - 2) S3.length) (U0 + 1) := ⟨_, rfl⟩
    refine s2b_baselp0_build_of_P1 (P1 := P1) hp2 hpq hqt hM4 hM_lt he2_eq hL_eq hS3_all hS2_all hS32_ms hS32_len
      he_bounds (by clear * - hdn; omega) (by clear * - hhi; omega) hw h30' h31' h32'
      (by clear * - hP1; omega) (by clear * - hP1; omega)
      (by clear * - hP1 hR h2e hS32_len hL_eq heb; omega) ?_
    rw [hrr0', hrr1', hrr2', hc1_1]
    have hP1_U0 : P1 ≤ U0 + 1 := by clear * - hP1; omega
    have hP3_U1 : S3.length - P1 ≤ U1 := by clear * - hP1 hdn hU01; omega
    refine ⟨by clear * - hP1_U0 hU0_eq hodd0 hodd2 hrr_pos; omega,
      by clear * - hP1_U0 hU0_eq hodd0 hodd2 hrr_pos; omega,
      by clear * - hP3_U1 hU1_eq hodd1 hodd2 hrr_pos; omega,
      by clear * - hP3_U1 hU1_eq hodd1 hodd2 hrr_pos; omega,
      by clear * - hP1_U0 hU0_eq hrr_sum1 hrr_pos hodd0 hodd2; omega,
      by clear * - hP3_U1 hU1_eq hrr_sum1 hrr_pos; omega,
      Or.inr (Or.inr (by clear * - hodd0 hrr_pos; omega))⟩

private lemma s2b_baselp0_finish_e1 {p q t U_unlp c1 W_lp M e2 eb_sh lp_fr e1 w0 w1 w2 : ℕ}
    {rest_other S3 S2 : List (ℕ × ℕ)}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hU : 1 ≤ U_unlp) (hc1 : 1 ≤ c1)
    (hW_pos : 1 ≤ W_lp) (hM4 : 4 ≤ M) (hM_lt : M < p + q - 1)
    (he2_eq : e2 = max 1 (M - t)) (hL_eq : rest_other.length = M - 2 - e2)
    (hS3_all : ∀ u ∈ S3, u.1 = 3) (hS2_all : ∀ u ∈ S2, u.1 = 2)
    (hS3_len : S3.length = (rest_other.map (fun u => u.1 - 2)).sum)
    (hS32_ms : (S3 : Multiset (ℕ × ℕ)) + (S2 : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)))
    (hS32_len : S3.length + S2.length = rest_other.length)
    (hS_eq : (rest_other.map (fun u => u.1 - 2)).sum + eb_sh = W_lp + U_unlp + c1)
    (hR_tot : p + q + t = 2 * M + 3 * W_lp + 2 * U_unlp + c1 + lp_fr)
    (he_bounds : 1 ≤ max 1 (M - q) ∧ max 1 (M - q) ≤ min (p - e2) (M - e2 - 1) ∧
      min (p - e2) (M - e2 - 1) ≤ M - e2 - 1 ∧ min (p - e2) (M - e2 - 1) + e2 ≤ p)
    (hlo : max 1 (M - q) ≤ e1) (hhi : e1 ≤ min (p - e2) (M - e2 - 1))
    (hw : w0 + w1 + w2 = W_lp)
    (h30 : 3 * w0 ≤ p - (e1 + e2)) (h31 : 3 * w1 ≤ q - (e2 + (M - e2 - e1)))
    (h32 : 3 * w2 ≤ t - (e1 + (M - e2 - e1)))
    (hLR : let rr0 := p - (e1 + e2) - 3 * w0
           let rr1 := q - (e2 + (M - e2 - e1)) - 3 * w1
           let rr2 := t - (e1 + (M - e2 - e1)) - 3 * w2
           let U0 := min (rr0 + rr2 + w0 + w2) (min ((rr0 + rr2 + c1 + 2 * (w0 + w2)) / 2) (w0 + w2 + U_unlp + c1))
           let U1 := min (rr1 + rr2 + w1 + w2) (min ((rr1 + rr2 + c1 + 2 * (w1 + w2)) / 2) (w1 + w2 + U_unlp + c1))
           S3.length ≤ (e1 - 1) + U1 ∧ e1 - 1 ≤ S2.length + U0) :
    S2bBaseLp0Goal p q t U_unlp c1 W_lp M e2 lp_fr rest_other := by
  obtain ⟨rr0, hrr0⟩ : ∃ x, x = p - (e1 + e2) - 3 * w0 := ⟨_, rfl⟩
  obtain ⟨rr1, hrr1⟩ : ∃ x, x = q - (e2 + (M - e2 - e1)) - 3 * w1 := ⟨_, rfl⟩
  obtain ⟨rr2, hrr2⟩ : ∃ x, x = t - (e1 + (M - e2 - e1)) - 3 * w2 := ⟨_, rfl⟩
  obtain ⟨U0, hU0⟩ : ∃ x, x = min (rr0 + rr2 + w0 + w2) (min ((rr0 + rr2 + c1 + 2 * (w0 + w2)) / 2) (w0 + w2 + U_unlp + c1)) := ⟨_, rfl⟩
  obtain ⟨U1, hU1⟩ : ∃ x, x = min (rr1 + rr2 + w1 + w2) (min ((rr1 + rr2 + c1 + 2 * (w1 + w2)) / 2) (w1 + w2 + U_unlp + c1)) := ⟨_, rfl⟩
  have hLR' : S3.length ≤ (e1 - 1) + U1 ∧ e1 - 1 ≤ S2.length + U0 := by
    rw [hU0, hU1, hrr0, hrr1, hrr2]; exact hLR
  rcases hLR' with ⟨hL, hR⟩
  have heb := s2b_e_bounds_arith he2_eq he_bounds hlo hhi
  have hrr_sum : rr0 + rr1 + rr2 = 2 * U_unlp + c1 + lp_fr := by
    have h32' : 3 * w2 ≤ t - (M - e2) := by rwa [heb.2.2.2.2.2.1] at h32
    have hrr2' : rr2 = t - (M - e2) - 3 * w2 := by rwa [heb.2.2.2.2.2.1] at hrr2
    have hsum3 := heb.2.2.2.2.2.2.2
    clear * - hrr0 hrr1 hrr2' h30 h31 h32' hw hsum3 hR_tot; omega
  have hU01 : S3.length ≤ U0 + U1 := by
    have h0 := hU0 ▸ min3_cases (rr0 + rr2 + w0 + w2) ((rr0 + rr2 + c1 + 2 * (w0 + w2)) / 2) (w0 + w2 + U_unlp + c1)
    have h1 := hU1 ▸ min3_cases (rr1 + rr2 + w1 + w2) ((rr1 + rr2 + c1 + 2 * (w1 + w2)) / 2) (w1 + w2 + U_unlp + c1)
    rcases h0 with h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 <;>
      (clear * - h0 h1 hU hc1 hW_pos hS_eq hS3_len hw hrr_sum; omega)
  by_cases hpar : 1 ≤ lp_fr ∨ 2 ≤ c1 ∨ ¬ (rr0 % 2 = 1 ∧ rr1 % 2 = 1 ∧ rr2 % 2 = 1)
  · obtain ⟨P1, hP1⟩ : ∃ x, x = min (min (e1 - 1) S3.length) U0 := ⟨_, rfl⟩
    refine s2b_baselp0_build_of_P1 (P1 := P1) hp2 hpq hqt hM4 hM_lt he2_eq hL_eq hS3_all hS2_all hS32_ms hS32_len
      he_bounds hlo hhi hw h30 h31 h32
      (by clear * - hP1; omega) (by clear * - hP1; omega)
      (by clear * - hP1 hR hS32_len hL_eq heb; omega) ?_
    rw [← hrr0, ← hrr1, ← hrr2]
    have hP1_U0 : P1 ≤ U0 := by clear * - hP1; omega
    have hP3_U1 : S3.length - P1 ≤ U1 := by clear * - hP1 hL hU01; omega
    have hU0_le : U0 ≤ rr0 + rr2 + w0 + w2 ∧ U0 ≤ (rr0 + rr2 + c1 + 2 * (w0 + w2)) / 2 ∧ U0 ≤ w0 + w2 + U_unlp + c1 := by
      rw [hU0]; exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    have hU1_le : U1 ≤ rr1 + rr2 + w1 + w2 ∧ U1 ≤ (rr1 + rr2 + c1 + 2 * (w1 + w2)) / 2 ∧ U1 ≤ w1 + w2 + U_unlp + c1 := by
      rw [hU1]; exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    exact ⟨by clear * - hP1_U0 hU0_le; omega, by clear * - hP1_U0 hU0_le; omega,
      by clear * - hP3_U1 hU1_le; omega, by clear * - hP3_U1 hU1_le; omega,
      by clear * - hP1_U0 hU0_le; omega, by clear * - hP3_U1 hU1_le; omega, hpar⟩
  · push Not at hpar
    exact s2b_baselp0_finish_odd hp2 hpq hqt hU hc1 hW_pos hM4 hM_lt he2_eq hL_eq hS3_all hS2_all
      hS3_len hS32_ms hS32_len hS_eq he_bounds hlo hhi hw h30 h31 h32 hrr0 hrr1 hrr2 hU0 hU1 hL hR
      heb hrr_sum hU01 hpar

private lemma s2b_find_baselp0_condL {p q t U_unlp c1 W_lp M e2 eb_sh lp_fr S3_len S2_len w2 m rr2 e1 : ℕ}
    (_hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hU : 1 ≤ U_unlp) (hc1 : 1 ≤ c1)
    (hW_pos : 1 ≤ W_lp) (heb_le2 : eb_sh ≤ 2) (_hM4 : 4 ≤ M) (_hM_lt : M < p + q - 1)
    (he2_eq : e2 = max 1 (M - t)) (hS32_len : S3_len + S2_len = M - 2 - e2)
    (hS_eq : S3_len + eb_sh = W_lp + U_unlp + c1)
    (hR_tot : p + q + t = 2 * M + 3 * W_lp + 2 * U_unlp + c1 + lp_fr)
    (he_bounds : 1 ≤ max 1 (M - q) ∧ max 1 (M - q) ≤ min (p - e2) (M - e2 - 1) ∧
      min (p - e2) (M - e2 - 1) ≤ M - e2 - 1 ∧ min (p - e2) (M - e2 - 1) + e2 ≤ p)
    (hw2_eq : w2 = min W_lp ((t - (M - e2)) / 3))
    (hm_eq : m = W_lp - w2) (hrr2_eq : rr2 = (t - (M - e2)) - 3 * w2)
    (he1_lo : max 1 (M - q) ≤ e1) (he1_hi : e1 ≤ min (p - e2) (M - e2 - 1))
    (hP1 : m ≤ (p - (e1 + e2)) / 3 + (q - (e2 + (M - e2 - e1))) / 3)
    (hPack_or : ∀ e, max 1 (M - q) ≤ e → e ≤ min (p - e2) (M - e2 - 1) →
      m ≤ (p - (e + e2)) / 3 + (q - (e2 + (M - e2 - e))) / 3 ∨
      (lp_fr = 0 ∧ U_unlp = 1 ∧ c1 = 1 ∧ rr2 = 2 ∧
        (p - (e + e2)) % 3 = 2 ∧ (q - (e2 + (M - e2 - e))) % 3 = 2))
    (hmax : ∀ e', e1 + 1 ≤ e' → e' ≤ min (p - e2) (M - e2 - 1) →
      m ≤ (p - (e' + e2)) / 3 + (q - (e2 + (M - e2 - e'))) / 3 →
      ¬ (let R0 := p - (e' + e2); let w0 := min m (R0 / 3); let rr0 := R0 - 3 * w0
         e' - 1 ≤ S2_len + min (rr0 + rr2 + w0 + w2) (min ((rr0 + rr2 + c1 + 2 * (w0 + w2)) / 2) (w0 + w2 + U_unlp + c1)))) :
    (let R0 := p - (e1 + e2); let R1 := q - (e2 + (M - e2 - e1))
    let w0 := min m (R0 / 3); let w1 := m - w0
    S3_len ≤ (e1 - 1) + min ((R1 - 3 * w1) + rr2 + w1 + w2)
      (min (((R1 - 3 * w1) + rr2 + c1 + 2 * (w1 + w2)) / 2) (w1 + w2 + U_unlp + c1))) := by
  obtain ⟨R0, hR0⟩ : ∃ x, x = p - (e1 + e2) := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ x, x = q - (e2 + (M - e2 - e1)) := ⟨_, rfl⟩
  obtain ⟨w0, hw0⟩ : ∃ x, x = min m (R0 / 3) := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ x, x = m - w0 := ⟨_, rfl⟩
  obtain ⟨rr0, hrr0⟩ : ∃ x, x = R0 - 3 * w0 := ⟨_, rfl⟩
  obtain ⟨rr1, hrr1⟩ : ∃ x, x = R1 - 3 * w1 := ⟨_, rfl⟩
  have heb := s2b_e_bounds_arith he2_eq he_bounds he1_lo he1_hi
  have h30 : 3 * w0 ≤ R0 := by clear * - hw0; omega
  have h31 : 3 * w1 ≤ R1 := by clear * - hw0 hw1 hP1 hR0 hR1; omega
  have hw_tot : w0 + w1 + w2 = W_lp := by
    have h1 : w2 ≤ W_lp := hw2_eq ▸ min_le_left _ _
    have h2 : w0 ≤ m := hw0 ▸ min_le_left _ _
    clear * - hw1 hm_eq h1 h2; omega
  have hrr_sum : rr0 + rr1 + rr2 = 2 * U_unlp + c1 + lp_fr := by
    have hR2_le : 3 * w2 ≤ t - (M - e2) := by clear * - hw2_eq; omega
    have hsum3 := heb.2.2.2.2.2.2.2
    clear * - hR0 hR1 hrr0 hrr1 hrr2_eq h30 h31 hR2_le hw_tot hsum3 hR_tot; omega
  obtain ⟨U0, hU0⟩ : ∃ x, x = min (rr0 + rr2 + w0 + w2) (min ((rr0 + rr2 + c1 + 2 * (w0 + w2)) / 2) (w0 + w2 + U_unlp + c1)) := ⟨_, rfl⟩
  obtain ⟨U1, hU1⟩ : ∃ x, x = min (rr1 + rr2 + w1 + w2) (min ((rr1 + rr2 + c1 + 2 * (w1 + w2)) / 2) (w1 + w2 + U_unlp + c1)) := ⟨_, rfl⟩
  have hU0_cases := hU0 ▸ min3_cases (rr0 + rr2 + w0 + w2) ((rr0 + rr2 + c1 + 2 * (w0 + w2)) / 2) (w0 + w2 + U_unlp + c1)
  have hU1_cases := hU1 ▸ min3_cases (rr1 + rr2 + w1 + w2) ((rr1 + rr2 + c1 + 2 * (w1 + w2)) / 2) (w1 + w2 + U_unlp + c1)
  have hU01 : S3_len ≤ U0 + U1 := by
    rcases hU0_cases with h0 | h0 | h0 <;> rcases hU1_cases with h1 | h1 | h1 <;>
      (clear * - h0 h1 hU hc1 hW_pos hS_eq hw_tot hrr_sum; omega)
  dsimp only
  rw [← hR0, ← hR1, ← hw0, ← hw1, ← hrr1, ← hU1]
  by_cases hlt1 : e1 < min (p - e2) (M - e2 - 1)
  · by_cases hp1 : m ≤ (p - (e1 + 1 + e2)) / 3 + (q - (e2 + (M - e2 - (e1 + 1)))) / 3
    · have hnc := hmax (e1 + 1) le_rfl (by clear * - hlt1; omega) hp1
      obtain ⟨R0', hR0'⟩ : ∃ x, x = p - (e1 + 1 + e2) := ⟨_, rfl⟩
      obtain ⟨w0', hw0'⟩ : ∃ x, x = min m (R0' / 3) := ⟨_, rfl⟩
      obtain ⟨rr0', hrr0'⟩ : ∃ x, x = R0' - 3 * w0' := ⟨_, rfl⟩
      obtain ⟨U0', hU0'⟩ : ∃ x, x = min (rr0' + rr2 + w0' + w2) (min ((rr0' + rr2 + c1 + 2 * (w0' + w2)) / 2) (w0' + w2 + U_unlp + c1)) := ⟨_, rfl⟩
      have hnc' : ¬ (e1 ≤ S2_len + U0') := by
        rw [hU0', hrr0', hw0', hR0']; simpa using hnc
      have hR0_step : R0' + 1 = R0 := by clear * - hR0 hR0' hlt1 he_bounds; omega
      have hwr_step : (w0' = w0 ∧ rr0' + 1 = rr0) ∨ (w0' + 1 = w0 ∧ rr0' = rr0 + 2 ∧ rr0 = 0) := by
        clear * - hw0 hw0' hrr0 hrr0' hR0_step; omega
      have hU0_step : U0' + 1 ≥ U0 := by
        have hU0'_cases := hU0' ▸ min3_cases (rr0' + rr2 + w0' + w2) ((rr0' + rr2 + c1 + 2 * (w0' + w2)) / 2) (w0' + w2 + U_unlp + c1)
        have hU0_le : U0 ≤ rr0 + rr2 + w0 + w2 ∧ U0 ≤ (rr0 + rr2 + c1 + 2 * (w0 + w2)) / 2 ∧ U0 ≤ w0 + w2 + U_unlp + c1 := by
          rw [hU0]; exact ⟨min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
        rcases hwr_step with ⟨hweq, hreq⟩ | ⟨hwdec, hrinc, _⟩
        · rcases hU0'_cases with h' | h' | h' <;> (clear * - h' hU0_le hweq hreq; omega)
        · rcases hU0'_cases with h' | h' | h' <;> (clear * - h' hU0_le hwdec hrinc; omega)
      by_contra hfail
      have hS2_0 : S2_len = 0 := by clear * - hU01 hU0_step hnc' hfail; omega
      have hU_drop : U0' + 1 = U0 ∧ U0 + U1 = S3_len := by clear * - hU01 hU0_step hnc' hfail; omega
      have hR2_0 : t - (M - e2) = 0 := by
        have htight_or : (w2 = 0 ∧ rr2 = 0) ∨
            (w2 = 0 ∧ rr2 = 1 ∧ c1 = 1 ∧ lp_fr = 0 ∧ rr0 % 2 = 1 ∧ U0 = (rr0 + rr2 + c1 + 2 * (w0 + w2)) / 2) := by
          rcases hU0_cases with h0 | h0 | h0 <;> rcases hU1_cases with h1 | h1 | h1 <;>
            (clear * - h0 h1 hU hc1 hW_pos hS_eq hw_tot hrr_sum hU_drop; omega)
        have htight : w2 = 0 ∧ rr2 = 0 := by
          rcases htight_or with h | ⟨hw20, hrr21, hc11, _, hodd0, hU0_B⟩
          · exact h
          · exfalso
            have hwr_eq : w0' = w0 ∧ rr0' + 1 = rr0 := by
              rcases hwr_step with h | ⟨_, _, hr0⟩
              · exact h
              · clear * - hodd0 hr0; omega
            have hU0_le' : U0 ≤ U0' := by
              have hU0_leC : U0 ≤ w0 + w2 + U_unlp + c1 := by
                rw [hU0]; exact (min_le_right _ _).trans (min_le_right _ _)
              rw [hU0']; apply le_min
              · clear * - hU0_B hwr_eq hw20 hrr21 hc11 hodd0; omega
              · apply le_min
                · clear * - hU0_B hwr_eq hw20 hrr21 hc11 hodd0; omega
                · clear * - hU0_leC hwr_eq; omega
            clear * - hU0_le' hU_drop; omega
        clear * - htight hw2_eq hrr2_eq; omega
      have ht_eq : t = M - e2 := by have := heb.2.2.2.2.2.2.1; clear * - hR2_0 this; omega
      have hR01_le : R0 + R1 + 3 * e2 ≤ M := by
        have hsum3 := heb.2.2.2.2.2.2.2
        have hM_ge := heb.2.2.2.1
        clear * - hpq hqt ht_eq hR0 hR1 hR2_0 hsum3 hM_ge; omega
      clear * - hU hc1 hW_pos heb_le2 hS_eq hS32_len hR_tot hS2_0 hR2_0 hR01_le hR0 hR1
        heb; omega
    · rcases hPack_or (e1 + 1) (by clear * - he1_lo; omega) (by clear * - hlt1; omega) with
        hp | ⟨hlp0, hU1_eq, hc11, hrr2_2, hr0'_2, hr1'_2⟩
      · exact absurd hp hp1
      · have hR0_step : p - (e1 + 1 + e2) + 1 = R0 := by clear * - hR0 hlt1 heb; omega
        by_cases hlt2 : e1 + 2 ≤ min (p - e2) (M - e2 - 1)
        · have hp2' : m ≤ (p - (e1 + 2 + e2)) / 3 + (q - (e2 + (M - e2 - (e1 + 2)))) / 3 := by
            rcases hPack_or (e1 + 2) (by clear * - he1_lo; omega) hlt2 with hp | ⟨_, _, _, _, hr0''_2, _⟩
            · exact hp
            · have : p - (e1 + 2 + e2) + 1 = p - (e1 + 1 + e2) := by clear * - hlt2 heb; omega
              clear * - hr0'_2 hr0''_2 this; omega
          have hnc2 := hmax (e1 + 2) (by clear * -; omega) hlt2 hp2'
          obtain ⟨R0'', hR0''⟩ : ∃ x, x = p - (e1 + 2 + e2) := ⟨_, rfl⟩
          obtain ⟨w0'', hw0''⟩ : ∃ x, x = min m (R0'' / 3) := ⟨_, rfl⟩
          obtain ⟨rr0'', hrr0''⟩ : ∃ x, x = R0'' - 3 * w0'' := ⟨_, rfl⟩
          obtain ⟨U0'', hU0''⟩ : ∃ x, x = min (rr0'' + rr2 + w0'' + w2) (min ((rr0'' + rr2 + c1 + 2 * (w0'' + w2)) / 2) (w0'' + w2 + U_unlp + c1)) := ⟨_, rfl⟩
          have hnc2' : ¬ (e1 + 1 ≤ S2_len + U0'') := by
            rw [hU0'', hrr0'', hw0'', hR0'']; simpa using hnc2
          have hR0_2 : R0'' + 2 = R0 := by clear * - hR0'' hR0_step hlt2 heb; omega
          have hrr0_0 : rr0 = 0 := by clear * - hlp0 hU1_eq hc11 hrr2_2 hr0'_2 hR0_step hrr_sum hrr0 hw0; omega
          have hw0_pos : 1 ≤ w0 := by clear * - hrr0_0 hrr0 hw0 hr0'_2 hR0_step; omega
          have hwr2 : w0'' + 1 = w0 ∧ rr0'' = 1 := by
            clear * - hrr0_0 hrr0 hw0 hw0_pos hw0'' hrr0'' hR0_2; omega
          have hU0_val : U0 = w0 + w2 + 1 := by
            rw [hU0, hrr0_0, hrr2_2, hc11, hU1_eq]
            rw [min_eq_right (le_trans (min_le_left _ _) (by clear * -; omega)),
                min_eq_left (by clear * -; omega)]
            clear * -; omega
          have hU0''_val : U0'' = w0 + w2 + 1 := by
            rw [hU0'', hwr2.2, hrr2_2, hc11, hU1_eq]
            rw [min_eq_right (le_trans (min_le_left _ _) (by clear * -; omega)),
                min_eq_left (by clear * -; omega)]
            clear * - hwr2; omega
          have hU01_plus : S3_len + 1 ≤ U0 + U1 := by
            rcases hU1_cases with h1 | h1 | h1 <;>
              (clear * - h1 hU0_val hlp0 hU1_eq hc11 hrr2_2 hrr0_0 hS_eq hrr_sum hw_tot; omega)
          clear * - hnc2' hU0_val hU0''_val hU01_plus; omega
        · have he1_eq_hi : e1 + 1 = M - e2 - 1 := by clear * - hlt1 hlt2 hr0'_2; omega
          have hk_eq : e1 = S3_len + S2_len := by clear * - he1_eq_hi hS32_len he2_eq; omega
          have hU1_pos : 1 ≤ U1 := by
            rw [hU1]; apply le_min
            · clear * - hrr2_2; omega
            · apply le_min <;> (clear * - hrr2_2 hc11 hU1_eq; omega)
          clear * - hk_eq hU1_pos; omega
  · have he_end : e1 = M - e2 - 1 ∨ e1 = p - e2 := by clear * - he1_hi hlt1; omega
    rcases he_end with hfull | hR0_0
    · clear * - hfull hS32_len he2_eq; omega
    · have hR0_zero : R0 = 0 := by clear * - hR0 hR0_0; omega
      have hw0_0 : w0 = 0 := by clear * - hw0 hR0_zero; omega
      have hrr0_0 : rr0 = 0 := by clear * - hrr0 hR0_zero; omega
      have hrr12 : rr1 + rr2 = 2 * U_unlp + c1 + lp_fr := by clear * - hrr_sum hrr0_0; omega
      have hw12 : w1 + w2 = W_lp := by
        have h1 : w2 ≤ W_lp := hw2_eq ▸ min_le_left _ _
        clear * - hw1 hm_eq hw0_0 h1; omega
      rw [hU1]; apply le_trans _ (Nat.le_add_left _ (e1 - 1)); apply le_min
      · clear * - hrr12 hw12 hS_eq; omega
      · apply le_min <;> (clear * - hrr12 hw12 hS_eq; omega)

private lemma s2b_find_baselp0_init {p q t U_unlp c1 W_lp M e2 eb_sh lp_fr S3_len S2_len w2 m rr2 : ℕ}
    (hM4 : 4 ≤ M) (he2_eq : e2 = max 1 (M - t)) (hS32_len : S3_len + S2_len = M - 2 - e2)
    (hS_eq : S3_len + eb_sh = W_lp + U_unlp + c1)
    (hR_tot : p + q + t = 2 * M + 3 * W_lp + 2 * U_unlp + c1 + lp_fr)
    (he_bounds : 1 ≤ max 1 (M - q) ∧ max 1 (M - q) ≤ min (p - e2) (M - e2 - 1) ∧
      min (p - e2) (M - e2 - 1) ≤ M - e2 - 1 ∧ min (p - e2) (M - e2 - 1) + e2 ≤ p)
    (hw2_eq : w2 = min W_lp ((t - (M - e2)) / 3))
    (hm_eq : m = W_lp - w2) (hrr2_eq : rr2 = (t - (M - e2)) - 3 * w2)
    (hPack_or : ∀ e1, max 1 (M - q) ≤ e1 → e1 ≤ min (p - e2) (M - e2 - 1) →
      m ≤ (p - (e1 + e2)) / 3 + (q - (e2 + (M - e2 - e1))) / 3 ∨
      (lp_fr = 0 ∧ U_unlp = 1 ∧ c1 = 1 ∧ rr2 = 2 ∧
        (p - (e1 + e2)) % 3 = 2 ∧ (q - (e2 + (M - e2 - e1))) % 3 = 2)) :
    ∃ e_st, max 1 (M - q) ≤ e_st ∧ e_st ≤ min (p - e2) (M - e2 - 1) ∧
      m ≤ (p - (e_st + e2)) / 3 + (q - (e2 + (M - e2 - e_st))) / 3 ∧
      (let R0 := p - (e_st + e2); let w0 := min m (R0 / 3); let rr0 := R0 - 3 * w0
       e_st - 1 ≤ S2_len + min (rr0 + rr2 + w0 + w2) (min ((rr0 + rr2 + c1 + 2 * (w0 + w2)) / 2) (w0 + w2 + U_unlp + c1))) := by
  let e1_lo := max 1 (M - q)
  let e1_hi := min (p - e2) (M - e2 - 1)
  have heb := s2b_e_bounds_arith he2_eq he_bounds le_rfl he_bounds.2.1
  by_cases hplo : m ≤ (p - (e1_lo + e2)) / 3 + (q - (e2 + (M - e2 - e1_lo))) / 3
  · refine ⟨e1_lo, le_rfl, he_bounds.2.1, hplo, ?_⟩
    dsimp only
    by_cases h1 : e1_lo = 1
    · simp [h1]
    · have hmq : e1_lo = M - q := by dsimp only [e1_lo] at h1 ⊢; omega
      have hR1_0 : q - (e2 + (M - e2 - e1_lo)) = 0 := by
        have hM : e1_lo + e2 + 1 ≤ M := heb.2.2.2.1
        clear * - hmq hM; omega
      have hw0_m : min m ((p - (e1_lo + e2)) / 3) = m := by clear * - hplo hR1_0; omega
      have h3m : 3 * m ≤ p - (e1_lo + e2) := by clear * - hw0_m; omega
      have h3w2 : 3 * w2 ≤ t - (M - e2) := by clear * - hw2_eq; omega
      have hw2_le : w2 ≤ W_lp := by rw [hw2_eq]; exact min_le_left _ _
      have hrr0_eq : p - (e1_lo + e2) - 3 * m + rr2 = 2 * U_unlp + c1 + lp_fr := by
        have hsum3 := heb.2.2.2.2.2.2.2
        clear * - hsum3 hR_tot hR1_0 h3m h3w2 hw2_le hm_eq hrr2_eq; omega
      have he_le_S : e1_lo - 1 ≤ S3_len + S2_len := by
        have hM : e1_lo + e2 + 1 ≤ M := heb.2.2.2.1
        clear * - hS32_len hM; omega
      rw [hw0_m]
      apply le_trans (b := S2_len + (W_lp + U_unlp + c1))
      · clear * - he_le_S hS_eq; omega
      · apply Nat.add_le_add_left; apply le_min
        · clear * - hrr0_eq hm_eq hw2_le; omega
        · apply le_min
          · clear * - hrr0_eq hm_eq hw2_le; omega
          · clear * - hm_eq hw2_le; omega
  · rcases hPack_or e1_lo le_rfl he_bounds.2.1 with hp | ⟨hlp0, hU1, hc11, hrr2_2, hr0_2, hr1_2⟩
    · exact absurd hp hplo
    · have h1 : e1_lo = 1 := by
        by_contra hne; have hmq : e1_lo = M - q := by dsimp only [e1_lo] at hne ⊢; clear * - hne; omega
        have hM : e1_lo + e2 + 1 ≤ M := heb.2.2.2.1
        have hq0 : q - (e2 + (M - e2 - e1_lo)) = 0 := by clear * - hmq hM; omega
        clear * - hr1_2 hq0; omega
      have hlt_hi : e1_lo + 1 ≤ e1_hi := by
        have hp_ge : e1_lo + e2 + 2 ≤ p := by clear * - hr0_2; omega
        dsimp only [e1_hi]; clear * - hp_ge hM4 he2_eq h1 hrr2_2 hrr2_eq; omega
      have hPack1 : m ≤ (p - (e1_lo + 1 + e2)) / 3 + (q - (e2 + (M - e2 - (e1_lo + 1)))) / 3 := by
        rcases hPack_or (e1_lo + 1) (by clear * -; omega) hlt_hi with hp' | ⟨_, _, _, _, hr0', _⟩
        · exact hp'
        · have hstep : p - (e1_lo + 1 + e2) + 1 = p - (e1_lo + e2) := by
            dsimp only [e1_hi] at hlt_hi; clear * - hlt_hi heb; omega
          clear * - hr0_2 hr0' hstep; omega
      refine ⟨e1_lo + 1, by clear * -; omega, hlt_hi, hPack1, ?_⟩
      dsimp only; rw [h1, hrr2_2, hU1, hc11]
      apply le_trans _ (Nat.le_add_left _ S2_len)
      apply le_min
      · clear * -; omega
      · apply le_min <;> (clear * -; omega)

private lemma s2b_find_baselp0 {p q t U_unlp c1 W_lp M e2 eb_sh lp_fr : ℕ}
    {rest_other : List (ℕ × ℕ)}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hU : 1 ≤ U_unlp) (hc1 : 1 ≤ c1)
    (hW_pos : 1 ≤ W_lp) (heb_le2 : eb_sh ≤ 2) (hM_lt : M < p + q - 1)
    (he2_eq : e2 = max 1 (M - t))
    (hL_eq : rest_other.length = M - 2 - e2)
    (hrest_23 : ∀ u ∈ rest_other, (u.1 = 2 ∨ u.1 = 3) ∧ u.2 = 0)
    (hS_eq : (rest_other.map (fun u => u.1 - 2)).sum + eb_sh = W_lp + U_unlp + c1)
    (hR_tot : p + q + t = 2 * M + 3 * W_lp + 2 * U_unlp + c1 + lp_fr) :
    S2bBaseLp0Goal p q t U_unlp c1 W_lp M e2 lp_fr rest_other := by
  let S3 := rest_other.filter (fun u => decide (u.1 = 3))
  let S2 := rest_other.filter (fun u => decide (u.1 = 2))
  have hS3_len : S3.length = (rest_other.map (fun u => u.1 - 2)).sum := by
    dsimp only [S3]; clear * - hrest_23
    induction rest_other with
    | nil => simp
    | cons a tl iht =>
      have ha := hrest_23 a (by simp)
      have htl := iht (fun u hu => hrest_23 u (List.mem_cons_of_mem _ hu))
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      rcases ha.1 with h2 | h3
      · simp [h2]; omega
      · simp [h3]; omega
  have hS32_ms : (S3 : Multiset (ℕ × ℕ)) + (S2 : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) := by
    dsimp only [S3, S2]; clear * - hrest_23
    induction rest_other with
    | nil => simp
    | cons a tl iht =>
      have ha := hrest_23 a (by simp)
      have htl := iht (fun u hu => hrest_23 u (List.mem_cons_of_mem _ hu))
      simp only [List.filter_cons]
      rcases ha.1 with h2 | h3
      · simp only [h2, show ¬ (2 = 3) by decide, decide_false, decide_true, Bool.false_eq_true,
          ↓reduceIte, multiset_coe_cons_eq, ← Multiset.singleton_add]; rw [← htl]; abel
      · simp only [h3, show ¬ (3 = 2) by decide, decide_false, decide_true, Bool.false_eq_true,
          ↓reduceIte, multiset_coe_cons_eq, ← Multiset.singleton_add]; rw [← htl]; abel
  have hS32_len : S3.length + S2.length = rest_other.length := by
    have := congrArg Multiset.card hS32_ms; simp at this; exact this
  have hS_oth_pos : 1 ≤ S3.length := by clear * - hU hc1 hW_pos heb_le2 hS_eq hS3_len; omega
  have hM4 : 4 ≤ M := by clear * - hS_oth_pos hS32_len hL_eq he2_eq; omega
  let e1_lo := max 1 (M - q)
  let e1_hi := min (p - e2) (M - e2 - 1)
  have he_bounds : 1 ≤ e1_lo ∧ e1_lo ≤ e1_hi ∧ e1_hi ≤ M - e2 - 1 ∧ e1_hi + e2 ≤ p := by
    clear * - hp2 hpq hqt hU hc1 hW_pos hM4 hM_lt he2_eq hR_tot; omega
  obtain ⟨w2, hw2_eq⟩ : ∃ x, x = min W_lp ((t - (M - e2)) / 3) := ⟨_, rfl⟩
  obtain ⟨m, hm_eq⟩ : ∃ x, x = W_lp - w2 := ⟨_, rfl⟩
  obtain ⟨rr2, hrr2_eq⟩ : ∃ x, x = (t - (M - e2)) - 3 * w2 := ⟨_, rfl⟩
  let Pack (e1 : ℕ) : Prop := m ≤ (p - (e1 + e2)) / 3 + (q - (e2 + (M - e2 - e1))) / 3
  let CondR (e1 : ℕ) : Prop :=
    let R0 := p - (e1 + e2); let w0 := min m (R0 / 3); let rr0 := R0 - 3 * w0
    e1 - 1 ≤ S2.length + min (rr0 + rr2 + w0 + w2) (min ((rr0 + rr2 + c1 + 2 * (w0 + w2)) / 2) (w0 + w2 + U_unlp + c1))
  have hPack_or : ∀ e1, e1_lo ≤ e1 → e1 ≤ e1_hi →
      Pack e1 ∨ (lp_fr = 0 ∧ U_unlp = 1 ∧ c1 = 1 ∧ rr2 = 2 ∧
        (p - (e1 + e2)) % 3 = 2 ∧ (q - (e2 + (M - e2 - e1))) % 3 = 2) := by
    intro e1 h1 h2
    have heb := s2b_e_bounds_arith he2_eq he_bounds h1 h2
    obtain ⟨A, hA⟩ : ∃ x, x = p - (e1 + e2) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ x, x = q - (e2 + (M - e2 - e1)) := ⟨_, rfl⟩
    have hR01 : A + B + rr2 = 3 * m + (2 * U_unlp + c1 + lp_fr) := by
      have h3w2 : 3 * w2 ≤ t - (M - e2) := by clear * - hw2_eq; omega
      have hw2_le : w2 ≤ W_lp := by rw [hw2_eq]; exact min_le_left _ _
      have hsum3 := heb.2.2.2.2.2.2.2
      rw [← hA, ← hB] at hsum3
      clear * - hsum3 hR_tot h3w2 hw2_le hm_eq hrr2_eq; omega
    have hrr2_le : rr2 ≤ 2 ∨ m = 0 := by
      rcases le_total W_lp ((t - (M - e2)) / 3) with hle | hle
      · right; rw [min_eq_left hle] at hw2_eq; clear * - hm_eq hw2_eq; omega
      · left; rw [min_eq_right hle] at hw2_eq; clear * - hrr2_eq hw2_eq; omega
    dsimp only [Pack]; rw [← hA, ← hB]
    by_cases hp : m ≤ A / 3 + B / 3
    · exact Or.inl hp
    · right
      have hrr2_2 : rr2 ≤ 2 := by
        rcases hrr2_le with h | hm0
        · exact h
        · clear * - hp hm0; omega
      exact ⟨by clear * - hU hc1 hR01 hrr2_2 hp; omega,
        by clear * - hU hc1 hR01 hrr2_2 hp; omega,
        by clear * - hU hc1 hR01 hrr2_2 hp; omega,
        by clear * - hU hc1 hR01 hrr2_2 hp; omega,
        by clear * - hU hc1 hR01 hrr2_2 hp; omega,
        by clear * - hU hc1 hR01 hrr2_2 hp; omega⟩
  have hex_st := s2b_find_baselp0_init hM4 he2_eq (by rw [hS32_len, hL_eq])
    (by rw [hS3_len]; exact hS_eq) hR_tot he_bounds hw2_eq hm_eq hrr2_eq hPack_or
  rcases hex_st with ⟨e_st, he_st_lo, he_st_hi, hP_st, hC_st⟩
  let HasGood (e : ℕ) : Prop := ∃ e', e ≤ e' ∧ e' ≤ e1_hi ∧ Pack e' ∧ CondR e'
  rcases nat_exists_max_in HasGood he_st_hi ⟨e_st, le_rfl, he_st_hi, hP_st, hC_st⟩ with
    ⟨e1, he1_ge, he1_le, ⟨e1', he1'_ge, he1'_le, hP1, hC1⟩, hmax⟩
  have he1_eq : e1' = e1 := by
    by_contra hne; exact hmax (by clear * - hne he1'_ge he1'_le; omega) ⟨e1', by clear * - hne he1'_ge; omega, he1'_le, hP1, hC1⟩
  subst e1'
  obtain ⟨w0, hw0⟩ : ∃ x, x = min m ((p - (e1 + e2)) / 3) := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ x, x = m - w0 := ⟨_, rfl⟩
  have h30 : 3 * w0 ≤ p - (e1 + e2) := by clear * - hw0; omega
  have h31 : 3 * w1 ≤ q - (e2 + (M - e2 - e1)) := by dsimp only [Pack] at hP1; clear * - hw0 hw1 hP1; omega
  have he13 : e1 + (M - e2 - e1) = M - e2 := by clear * - he1_le; omega
  have h32 : 3 * w2 ≤ t - (e1 + (M - e2 - e1)) := by
    rw [he13]; clear * - hw2_eq; omega
  have hCondL := s2b_find_baselp0_condL hp2 hpq hqt hU hc1 hW_pos heb_le2 hM4 hM_lt he2_eq
    (by rw [hS32_len, hL_eq]) (by rw [hS3_len]; exact hS_eq) hR_tot he_bounds hw2_eq hm_eq hrr2_eq
    (by clear * - he1_ge he_st_lo; omega) he1_le hP1 hPack_or
    (fun e' hge hle hp' hc' => hmax (by clear * - hge hle; omega) ⟨e', hge, hle, hp', hc'⟩)
  have hrr2_e1 : t - (e1 + (M - e2 - e1)) - 3 * w2 = rr2 := by
    rw [he13, hrr2_eq]
  have hw_tot : w0 + w1 + w2 = W_lp := by
    have h1 : w2 ≤ W_lp := hw2_eq ▸ min_le_left _ _
    have h2 : w0 ≤ m := hw0 ▸ min_le_left _ _
    clear * - hw1 hm_eq h1 h2; omega
  exact s2b_baselp0_finish_e1 (e1 := e1) (w0 := w0) (w1 := w1) (w2 := w2)
    hp2 hpq hqt hU hc1 hW_pos hM4 hM_lt he2_eq hL_eq
    (fun u hu => by have := (List.mem_filter.mp hu).2; simpa using this)
    (fun u hu => by have := (List.mem_filter.mp hu).2; simpa using this)
    hS3_len hS32_ms hS32_len hS_eq hR_tot he_bounds (by clear * - he1_ge he_st_lo; omega) he1_le
    hw_tot h30 h31 h32
    ⟨by rw [hrr2_e1, hw1, hw0]; exact hCondL, by rw [hrr2_e1, hw0]; exact hC1⟩

private lemma s2b_3bin_pack {out_lps : List ℕ} {L_max R0 R1 R2 SLACK : ℕ}
    (hL_max : ∀ lp ∈ out_lps, lp ≤ L_max)
    (hsum_R : R0 + R1 + R2 = (out_lps.map (2 + ·)).sum + SLACK)
    (hslack : 2 * L_max + 2 ≤ SLACK) :
    (let w2 := prefixFitCnt out_lps R2
    let rem_out := out_lps.drop w2
    let w0 := prefixFitCnt rem_out R0
    let w1 := prefixFitCnt rem_out R1
    ((rem_out.drop w0).map (2 + ·)).sum ≤ R1 ∧
    ((rem_out.drop w1).map (2 + ·)).sum ≤ R0) := by
  intro w2 rem_out w0 w1
  have hsp2 : (out_lps.map (2 + ·)).sum =
      ((out_lps.take w2).map (2 + ·)).sum + (rem_out.map (2 + ·)).sum := by
    have := congrArg (fun l => (l.map (2 + ·)).sum) (List.take_append_drop w2 out_lps)
    simp only [List.map_append, List.sum_append] at this; exact this.symm
  have hsum2 := prefixFitCnt_sum_le out_lps R2
  have hrr2 : R2 - ((out_lps.take w2).map (2 + ·)).sum ≤ L_max + 1 ∨ rem_out = [] := by
    by_cases hlt : w2 < out_lps.length
    · left
      have hrem := prefixFitCnt_rem_lt out_lps R2 hlt
      have hle := hL_max (out_lps[w2]'hlt) (List.getElem_mem hlt)
      dsimp only [w2] at hle ⊢; omega
    · right; apply List.eq_nil_of_length_eq_zero
      have := prefixFitCnt_le_len out_lps R2; simp [rem_out]; omega
  have hrem_max : ∀ lp ∈ rem_out, lp ≤ L_max := fun lp hlp => hL_max lp (List.mem_of_mem_drop hlp)
  constructor
  · have hsp0 : (rem_out.map (2 + ·)).sum =
        ((rem_out.take w0).map (2 + ·)).sum + ((rem_out.drop w0).map (2 + ·)).sum := by
      have := congrArg (fun l => (l.map (2 + ·)).sum) (List.take_append_drop w0 rem_out)
      simp only [List.map_append, List.sum_append] at this; exact this.symm
    have hsum0 := prefixFitCnt_sum_le rem_out R0
    by_cases hlt0 : w0 < rem_out.length
    · have hrem0 := prefixFitCnt_rem_lt rem_out R0 hlt0
      have hle0 := hrem_max (rem_out[w0]'hlt0) (List.getElem_mem hlt0)
      rcases hrr2 with hrr2_le | hnil
      · dsimp only [w0, w2] at hsp2 hsp0 hrr2_le hle0 ⊢; omega
      · simp [hnil] at hlt0
    · have hdrop0 : rem_out.drop w0 = [] := by
        apply List.eq_nil_of_length_eq_zero; have := prefixFitCnt_le_len rem_out R0; simp; omega
      simp [hdrop0]
  · have hsp1 : (rem_out.map (2 + ·)).sum =
        ((rem_out.take w1).map (2 + ·)).sum + ((rem_out.drop w1).map (2 + ·)).sum := by
      have := congrArg (fun l => (l.map (2 + ·)).sum) (List.take_append_drop w1 rem_out)
      simp only [List.map_append, List.sum_append] at this; exact this.symm
    have hsum1 := prefixFitCnt_sum_le rem_out R1
    by_cases hlt1 : w1 < rem_out.length
    · have hrem1 := prefixFitCnt_rem_lt rem_out R1 hlt1
      have hle1 := hrem_max (rem_out[w1]'hlt1) (List.getElem_mem hlt1)
      rcases hrr2 with hrr2_le | hnil
      · dsimp only [w1, w2] at hsp2 hsp1 hrr2_le hle1 ⊢; omega
      · simp [hnil] at hlt1
    · have hdrop1 : rem_out.drop w1 = [] := by
        apply List.eq_nil_of_length_eq_zero; have := prefixFitCnt_le_len rem_out R1; simp; omega
      simp [hdrop1]

private def S2bWlpGoal (p q t c1 M e2 : ℕ) (rest_other : List (ℕ × ℕ)) (out_lps : List ℕ) : Prop :=
  ∃ (e1 e3 : ℕ) (out0 out1 out2 : List ℕ) (p1_items p3_items : List (ℕ × ℕ)),
    1 ≤ e1 ∧ 1 ≤ e3 ∧ e1 + e2 + e3 = M ∧
    ((out0 ++ out1 ++ out2 : List ℕ) : Multiset ℕ) = (out_lps : Multiset ℕ) ∧
    (out0.map (2 + ·)).sum ≤ p - (e1 + e2) ∧
    (out1.map (2 + ·)).sum ≤ q - (e2 + e3) ∧
    (out2.map (2 + ·)).sum ≤ t - (e1 + e3) ∧
    e1 + e2 ≤ p ∧ e2 + e3 ≤ q ∧ e1 + e3 ≤ t ∧
    p1_items.length = e1 - 1 ∧ p3_items.length = e3 - 1 ∧
    (p1_items : Multiset (ℕ × ℕ)) + (p3_items : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) ∧
    (let rr0 := p - (e1 + e2) - (out0.map (2 + ·)).sum
     let rr1 := q - (e2 + e3) - (out1.map (2 + ·)).sum
     let rr2 := t - (e1 + e3) - (out2.map (2 + ·)).sum
     let P1 := (p1_items.map (fun u => u.1 - 2)).sum
     let P1_lp := (p1_items.map Prod.snd).sum
     let P3 := (p3_items.map (fun u => u.1 - 2)).sum
     let P3_lp := (p3_items.map Prod.snd).sum
     P1_lp ≤ rr0 + rr2 ∧ P1 + P1_lp ≤ rr0 + rr2 + out0.length + out2.length ∧
     2 * P1 + P1_lp ≤ rr0 + rr2 + c1 + 2 * (out0.length + out2.length) ∧
     P3_lp ≤ rr1 + rr2 ∧ P3 + P3_lp ≤ rr1 + rr2 + out1.length + out2.length ∧
     2 * P3 + P3_lp ≤ rr1 + rr2 + c1 + 2 * (out1.length + out2.length) ∧
     out0.length ≤ P1 ∧ (out1.length ≤ P3 ∨ P1 ≤ out0.length + 1))

private def S2bWlpValid (p q M e2 L : ℕ) (rem_out : List ℕ) (e1 w0 : ℕ) : Prop :=
  max 1 (M - q) ≤ e1 ∧ e1 ≤ min (p - e2) (M - e2 - 1) ∧
  w0 ≤ rem_out.length ∧ w0 ≤ e1 - 1 ∧ rem_out.length - w0 ≤ L - (e1 - 1) ∧
  ((rem_out.take w0).map (2 + ·)).sum ≤ p - (e1 + e2) ∧
  ((rem_out.drop w0).map (2 + ·)).sum ≤ q - (e2 + (M - e2 - e1))

private def S2bWlpGood1 (p c1 e2 w2 rr2 : ℕ) (rem_out : List ℕ) (S3_fix : List (ℕ × ℕ))
    (e1 w0 : ℕ) (T : List (ℕ × ℕ)) : Prop :=
  let rr0 := p - (e1 + e2) - ((rem_out.take w0).map (2 + ·)).sum
  let p1 := S3_fix.take w0 ++ T
  let P1 := (p1.map (fun u => u.1 - 2)).sum
  let P1_lp := (p1.map Prod.snd).sum
  P1_lp ≤ rr0 + rr2 ∧ P1 + P1_lp ≤ rr0 + rr2 + w0 + w2 ∧
  2 * P1 + P1_lp ≤ rr0 + rr2 + c1 + 2 * (w0 + w2)

private def S2bWlpGood3 (q c1 M e2 w2 rr2 : ℕ) (rem_out : List ℕ) (S3_fix : List (ℕ × ℕ))
    (e1 w0 : ℕ) (Tc : List (ℕ × ℕ)) : Prop :=
  let rr1 := q - (e2 + (M - e2 - e1)) - ((rem_out.drop w0).map (2 + ·)).sum
  let p3 := S3_fix.drop w0 ++ Tc
  let P3 := (p3.map (fun u => u.1 - 2)).sum
  let P3_lp := (p3.map Prod.snd).sum
  P3_lp ≤ rr1 + rr2 ∧ P3 + P3_lp ≤ rr1 + rr2 + (rem_out.length - w0) + w2 ∧
  2 * P3 + P3_lp ≤ rr1 + rr2 + c1 + 2 * ((rem_out.length - w0) + w2)

private def S2bWlpEx1 (p c1 e2 w2 rr2 : ℕ) (rem_out : List ℕ) (S3_fix free : List (ℕ × ℕ))
    (e1 w0 : ℕ) : Prop :=
  ∃ T Tc : List (ℕ × ℕ), T.length = (e1 - 1) - w0 ∧
    (T : Multiset (ℕ × ℕ)) + (Tc : Multiset (ℕ × ℕ)) = (free : Multiset (ℕ × ℕ)) ∧
    S2bWlpGood1 p c1 e2 w2 rr2 rem_out S3_fix e1 w0 T

private lemma s2b_wlp_done {p q t c1 M e2 w2 e1 w0 : ℕ}
    {rest_other S3_fix free T Tc : List (ℕ × ℕ)} {out_lps : List ℕ}
    (_hp2 : 2 ≤ p) (_hpq : p ≤ q) (_hqt : q ≤ t) (_hM4 : 4 ≤ M) (_hM_lt : M < p + q - 1)
    (he2_eq : e2 = max 1 (M - t)) (hL_eq : rest_other.length = M - 2 - e2)
    (he_bounds : 1 ≤ max 1 (M - q) ∧ max 1 (M - q) ≤ min (p - e2) (M - e2 - 1) ∧
      min (p - e2) (M - e2 - 1) ≤ M - e2 - 1 ∧ min (p - e2) (M - e2 - 1) + e2 ≤ p)
    (hw2_le : w2 ≤ out_lps.length)
    (hout2_le : ((out_lps.take w2).map (2 + ·)).sum ≤ t - (M - e2))
    (hS3_fix_len : S3_fix.length = (out_lps.drop w2).length)
    (hfree_len : free.length = rest_other.length - (out_lps.drop w2).length)
    (hS3_free_ms : (S3_fix : Multiset (ℕ × ℕ)) + (free : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)))
    (hS3_fix_sum_a : ∀ k ≤ (out_lps.drop w2).length, ((S3_fix.take k).map (fun u => u.1 - 2)).sum = k)
    (hS3_drop_sum_a : ∀ k ≤ (out_lps.drop w2).length,
      ((S3_fix.drop k).map (fun u => u.1 - 2)).sum = (out_lps.drop w2).length - k)
    (hval : S2bWlpValid p q M e2 rest_other.length (out_lps.drop w2) e1 w0)
    (hT_len : T.length = (e1 - 1) - w0)
    (hT_ms : (T : Multiset (ℕ × ℕ)) + (Tc : Multiset (ℕ × ℕ)) = (free : Multiset (ℕ × ℕ)))
    (hG1 : S2bWlpGood1 p c1 e2 w2 (t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum)
      (out_lps.drop w2) S3_fix e1 w0 T)
    (hG3 : S2bWlpGood3 q c1 M e2 w2 (t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum)
      (out_lps.drop w2) S3_fix e1 w0 Tc) :
    S2bWlpGoal p q t c1 M e2 rest_other out_lps := by
  rcases hval with ⟨hlo, hhi, hw0_m, hw0_k, hw1_k, hc0, hc1'⟩
  have heb := s2b_e_bounds_arith he2_eq he_bounds hlo hhi
  let out2 := out_lps.take w2
  let rem_out := out_lps.drop w2
  let e3 := M - e2 - e1
  have hsp_out : ((rem_out.take w0 ++ rem_out.drop w0 ++ out2 : List ℕ) : Multiset ℕ) = (out_lps : Multiset ℕ) := by
    rw [List.take_append_drop]; simp only [out2, rem_out, multiset_coe_append_eq]
    rw [add_comm, ← multiset_coe_append_eq, List.take_append_drop]
  have hms_tot : ((S3_fix.take w0 ++ T : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) +
      ((S3_fix.drop w0 ++ Tc : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) := by
    rw [← hS3_free_ms, ← hT_ms]
    have hsp : (S3_fix.take w0 : Multiset (ℕ × ℕ)) + (S3_fix.drop w0 : Multiset (ℕ × ℕ)) =
        (S3_fix : Multiset (ℕ × ℕ)) := by rw [← multiset_coe_append_eq, List.take_append_drop]
    simp only [multiset_coe_append_eq]; rw [← hsp]; abel
  have hTc_len : Tc.length = (e3 - 1) - (rem_out.length - w0) := by
    have hcard_T := congrArg Multiset.card hT_ms
    simp only [Multiset.card_add, Multiset.coe_card, hT_len, hfree_len] at hcard_T
    dsimp only [e3, rem_out]
    clear * - hcard_T hw0_m hw0_k hw1_k heb hL_eq; omega
  have he13_eq : e1 + e3 = M - e2 := heb.2.2.2.2.2.1
  refine ⟨e1, e3, rem_out.take w0, rem_out.drop w0, out2, S3_fix.take w0 ++ T, S3_fix.drop w0 ++ Tc,
    heb.1, by dsimp only [e3]; clear * - heb; omega,
    by dsimp only [e3]; clear * - heb; omega, hsp_out, hc0, hc1',
    by rw [he13_eq]; exact hout2_le,
    heb.2.2.1, heb.2.2.2.2.1,
    by rw [he13_eq]; exact heb.2.2.2.2.2.2.1,
    by rw [List.length_append, List.length_take, hS3_fix_len, hT_len]; clear * - hw0_m hw0_k; omega,
    by rw [List.length_append, List.length_drop, hS3_fix_len, hTc_len]; dsimp only [e3, rem_out]; clear * - hw0_m hw1_k hL_eq heb; omega,
    hms_tot, ?_⟩
  have hlen0 : (rem_out.take w0).length = w0 := by rw [List.length_take]; dsimp only [rem_out]; exact min_eq_left hw0_m
  have hlen1 : (rem_out.drop w0).length = rem_out.length - w0 := by simp
  have hw2_len : out2.length = w2 := by simp [out2, hw2_le]
  have hP1_ge : w0 ≤ ((S3_fix.take w0 ++ T).map (fun u => u.1 - 2)).sum := by
    rw [List.map_append, List.sum_append, hS3_fix_sum_a w0 hw0_m]; omega
  have hP3_ge : rem_out.length - w0 ≤ ((S3_fix.drop w0 ++ Tc).map (fun u => u.1 - 2)).sum := by
    rw [List.map_append, List.sum_append, hS3_drop_sum_a w0 hw0_m]; dsimp only [rem_out]; omega
  dsimp only [S2bWlpGood1, S2bWlpGood3] at hG1 hG3
  simpa only [he13_eq, hlen0, hlen1, hw2_len] using
    ⟨hG1.1, hG1.2.1, hG1.2.2, hG3.1, hG3.2.1, hG3.2.2, hP1_ge, Or.inl hP3_ge⟩

private lemma s2b_wlp_sums {p q t U_unlp c1 M e2 w2 lp_fr e1 w0 S3_len : ℕ}
    {rest_other S3_fix free T Tc : List (ℕ × ℕ)} {out_lps : List ℕ}
    (_hp2 : 2 ≤ p) (_hpq : p ≤ q) (_hqt : q ≤ t) (_hM4 : 4 ≤ M) (_hM_lt : M < p + q - 1)
    (he2_eq : e2 = max 1 (M - t))
    (he_bounds : 1 ≤ max 1 (M - q) ∧ max 1 (M - q) ≤ min (p - e2) (M - e2 - 1) ∧
      min (p - e2) (M - e2 - 1) ≤ M - e2 - 1 ∧ min (p - e2) (M - e2 - 1) + e2 ≤ p)
    (hS3_len : S3_len = (rest_other.map (fun u => u.1 - 2)).sum)
    (hR_tot : p + q + t = 2 * M + (out_lps.map (2 + ·)).sum + 2 * U_unlp + c1 +
      (lp_fr + (rest_other.map Prod.snd).sum))
    (hout2_le : ((out_lps.take w2).map (2 + ·)).sum ≤ t - (M - e2))
    (hS3_free_ms : (S3_fix : Multiset (ℕ × ℕ)) + (free : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)))
    (hS3_fix_sum_a : ∀ k ≤ (out_lps.drop w2).length, ((S3_fix.take k).map (fun u => u.1 - 2)).sum = k)
    (hS3_drop_sum_a : ∀ k ≤ (out_lps.drop w2).length,
      ((S3_fix.drop k).map (fun u => u.1 - 2)).sum = (out_lps.drop w2).length - k)
    (hval : S2bWlpValid p q M e2 rest_other.length (out_lps.drop w2) e1 w0)
    (hT_ms : (T : Multiset (ℕ × ℕ)) + (Tc : Multiset (ℕ × ℕ)) = (free : Multiset (ℕ × ℕ))) :
    (p - (e1 + e2) - (((out_lps.drop w2).take w0).map (2 + ·)).sum) +
      (q - (e2 + (M - e2 - e1)) - (((out_lps.drop w2).drop w0).map (2 + ·)).sum) +
      (t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum) =
      2 * U_unlp + c1 + lp_fr + (rest_other.map Prod.snd).sum ∧
    ((S3_fix.take w0 ++ T).map (fun x => x.1 - 2)).sum +
      ((S3_fix.drop w0 ++ Tc).map (fun x => x.1 - 2)).sum = S3_len ∧
    ((S3_fix.take w0 ++ T).map Prod.snd).sum +
      ((S3_fix.drop w0 ++ Tc).map Prod.snd).sum = (rest_other.map Prod.snd).sum ∧
    w0 ≤ ((S3_fix.take w0 ++ T).map (fun x => x.1 - 2)).sum ∧
    (out_lps.drop w2).length - w0 ≤ ((S3_fix.drop w0 ++ Tc).map (fun x => x.1 - 2)).sum := by
  have hsp2 : (out_lps.map (2 + ·)).sum =
      ((out_lps.take w2).map (2 + ·)).sum + ((out_lps.drop w2).map (2 + ·)).sum := by
    have := congrArg (fun l => (l.map (2 + ·)).sum) (List.take_append_drop w2 out_lps)
    simp only [List.map_append, List.sum_append] at this; exact this.symm
  have hsp0 : ((out_lps.drop w2).map (2 + ·)).sum =
      (((out_lps.drop w2).take w0).map (2 + ·)).sum + (((out_lps.drop w2).drop w0).map (2 + ·)).sum := by
    have := congrArg (fun l => (l.map (2 + ·)).sum) (List.take_append_drop w0 (out_lps.drop w2))
    simp only [List.map_append, List.sum_append] at this; exact this.symm
  have hms_tot : ((S3_fix.take w0 ++ T : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) +
      ((S3_fix.drop w0 ++ Tc : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) := by
    rw [← hS3_free_ms, ← hT_ms]
    have hsp : (S3_fix.take w0 : Multiset (ℕ × ℕ)) + (S3_fix.drop w0 : Multiset (ℕ × ℕ)) =
        (S3_fix : Multiset (ℕ × ℕ)) := by rw [← multiset_coe_append_eq, List.take_append_drop]
    simp only [multiset_coe_append_eq]; rw [← hsp]; abel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases hval with ⟨hlo, hhi, _, _, _, hc0, hc1'⟩
    have heb := s2b_e_bounds_arith he2_eq he_bounds hlo hhi
    have hsum3 := heb.2.2.2.2.2.2.2
    clear * - hsum3 hc0 hc1' hout2_le hsp2 hsp0 hR_tot; omega
  · have := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map (fun x => x.1 - 2)).sum) hms_tot
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at this; rw [this, hS3_len]
  · have := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map Prod.snd).sum) hms_tot
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at this; exact this
  · simp only [List.map_append, List.sum_append, hS3_fix_sum_a w0 hval.2.2.1]; omega
  · simp only [List.map_append, List.sum_append, hS3_drop_sum_a w0 hval.2.2.1]; omega

private lemma s2b_wlp_good3_of_fail_add {U c1 eb lp_fr w0 w1 w2 rr0 rr1 rr2 P1 P1_lp P3 P3_lp P1' P1_lp' va vl : ℕ}
    (hU : 1 ≤ U) (hc1 : 1 ≤ c1) (heb : eb ≤ 2)
    (hS : P1 + P3 + eb = w0 + w1 + w2 + U + c1)
    (hR : rr0 + rr1 + rr2 = 2 * U + c1 + lp_fr + (P1_lp + P3_lp))
    (hP1_ge : w0 ≤ P1) (hP3_ge : w1 ≤ P3)
    (hP1' : P1' ≤ P1 + va) (hP1_lp' : P1_lp' ≤ P1_lp + vl)
    (hva : va ≤ 1)
    (hvb : vl ≤ 2 * eb + lp_fr ∧ 1 + vl ≤ 2 * eb + lp_fr ∧ vl ≤ eb + lp_fr ∧ 2 * vl ≤ lp_fr + eb)
    (hnf : ¬ (P1_lp' ≤ rr0 + rr2 ∧ P1' + P1_lp' ≤ rr0 + rr2 + w0 + w2 ∧
      2 * P1' + P1_lp' ≤ rr0 + rr2 + c1 + 2 * (w0 + w2))) :
    P3_lp ≤ rr1 + rr2 ∧ P3 + P3_lp ≤ rr1 + rr2 + w1 + w2 ∧
    2 * P3 + P3_lp ≤ rr1 + rr2 + c1 + 2 * (w1 + w2) := by
  rcases not_and_or.mp hnf with h1 | h23
  · clear * - hU hc1 heb hS hR hP1_ge hP3_ge hP1' hP1_lp' hva hvb h1; omega
  · rcases not_and_or.mp h23 with h2 | h3
    · clear * - hU hc1 heb hS hR hP1_ge hP3_ge hP1' hP1_lp' hva hvb h2; omega
    · clear * - hU hc1 heb hS hR hP1_ge hP3_ge hP1' hP1_lp' hva hvb h3; omega

private lemma s2b_wlp_good3_of_fail_w0_up
    {U c1 eb W0_2 W1_2 w0 w1 w2 rr0 rr0' rr1 rr2 lp_add x_l P1 P1_lp P3 P3_lp P1' P1_lp' : ℕ}
    (hU : 1 ≤ U) (hc1 : 1 ≤ c1)
    (hS : P1 + P3 + eb = w0 + w1 + w2 + U + c1)
    (hR : rr0 + rr1 + rr2 = 2 * U + c1 + (W0_2 + W1_2) + (P1_lp + P3_lp))
    (hrr0 : rr0' + (2 + lp_add) = rr0)
    (hxnew : x_l ≤ W0_2 ∧ x_l ≤ W1_2) (hlp_add : lp_add ≤ W0_2 + 1 ∧ lp_add ≤ W1_2 + 1)
    (hP1_ge : w0 ≤ P1) (hP3_ge : w1 ≤ P3)
    (hcase : (w0 + 1 ≤ P1 ∧ P1' = P1 ∧ P1_lp' ≤ P1_lp + x_l) ∨
      (P1' = P1 + 1 ∧ P1_lp' + 2 ≤ P1_lp + x_l) ∨
      (P1' = P1 + 1 ∧ P1_lp' ≤ P1_lp + x_l ∧ P1 = w0 ∧ P3 = w1))
    (hnf : ¬ (P1_lp' ≤ rr0' + rr2 ∧ P1' + P1_lp' ≤ rr0' + rr2 + (w0 + 1) + w2 ∧
      2 * P1' + P1_lp' ≤ rr0' + rr2 + c1 + 2 * (w0 + 1 + w2))) :
    P3_lp ≤ rr1 + rr2 ∧ P3 + P3_lp ≤ rr1 + rr2 + w1 + w2 ∧
    2 * P3 + P3_lp ≤ rr1 + rr2 + c1 + 2 * (w1 + w2) := by
  rcases hcase with ⟨hP1_s, h1a, h1l⟩ | ⟨h2a, h2l⟩ | ⟨h3a, h3l, h3p1, h3eq⟩
  · rcases not_and_or.mp hnf with h1 | h23
    · clear * - hU hc1 hS hR hrr0 hxnew hlp_add hP1_s hP3_ge h1a h1l h1; omega
    · rcases not_and_or.mp h23 with h2 | h3
      · clear * - hU hc1 hS hR hrr0 hxnew hlp_add hP1_s hP3_ge h1a h1l h2; omega
      · clear * - hU hc1 hS hR hrr0 hxnew hlp_add hP1_s hP3_ge h1a h1l h3; omega
  · rcases not_and_or.mp hnf with h1 | h23
    · clear * - hU hc1 hS hR hrr0 hxnew hlp_add hP1_ge hP3_ge h2a h2l h1; omega
    · rcases not_and_or.mp h23 with h2 | h3
      · clear * - hU hc1 hS hR hrr0 hxnew hlp_add hP1_ge hP3_ge h2a h2l h2; omega
      · clear * - hU hc1 hS hR hrr0 hxnew hlp_add hP1_ge hP3_ge h2a h2l h3; omega
  · rcases not_and_or.mp hnf with h1 | h23
    · clear * - hU hc1 hS hR hrr0 hxnew hlp_add h3p1 h3a h3l h3eq h1; omega
    · rcases not_and_or.mp h23 with h2 | h3
      · clear * - hU hc1 hS hR hrr0 hxnew hlp_add h3p1 h3a h3l h3eq h2; omega
      · clear * - hU hc1 hS hR hrr0 hxnew hlp_add h3p1 h3a h3l h3eq h3; omega

private lemma s2b_wlp_good3_of_fail_e1_up {U c1 eb lp_fr w0 w1 w2 rr0 rr0' rr1 rr2 P1 P1_lp P3 P3_lp P1' P1_lp' va vl : ℕ}
    (hU : 1 ≤ U) (hc1 : 1 ≤ c1) (heb : eb ≤ 2)
    (hS : P1 + P3 + eb = w0 + w1 + w2 + U + c1)
    (hR : rr0 + rr1 + rr2 = 2 * U + c1 + lp_fr + (P1_lp + P3_lp))
    (hP1_ge : w0 ≤ P1) (hP3_ge : w1 + va ≤ P3) (hrr0 : rr0' + 1 = rr0)
    (hP1' : P1' = P1 + va) (hP1_lp' : P1_lp' = P1_lp + vl)
    (hva : va ≤ 1)
    (hvb : vl ≤ 2 * eb + lp_fr ∧ 1 + vl ≤ 2 * eb + lp_fr ∧ vl ≤ eb + lp_fr ∧ 2 * vl ≤ lp_fr + eb)
    (hnf : ¬ (P1_lp' ≤ rr0' + rr2 ∧ P1' + P1_lp' ≤ rr0' + rr2 + w0 + w2 ∧
      2 * P1' + P1_lp' ≤ rr0' + rr2 + c1 + 2 * (w0 + w2))) :
    P3_lp ≤ rr1 + rr2 ∧ P3 + P3_lp ≤ rr1 + rr2 + w1 + w2 ∧
    2 * P3 + P3_lp ≤ rr1 + rr2 + c1 + 2 * (w1 + w2) := by
  rcases not_and_or.mp hnf with h1 | h23
  · clear * - hU hc1 heb hS hR hP1_ge hP3_ge hrr0 hP1' hP1_lp' hva hvb h1; omega
  · rcases not_and_or.mp h23 with h2 | h3
    · clear * - hU hc1 heb hS hR hP1_ge hP3_ge hrr0 hP1' hP1_lp' hva hvb h2; omega
    · clear * - hU hc1 heb hS hR hP1_ge hP3_ge hrr0 hP1' hP1_lp' hva hvb h3; omega

private lemma s2b_wlp_good3_of_fail_drop {U c1 eb lp_fr w0 w0' w1 w2 rr0 rr1 rr2 lp_drop P1 P1_lp P3 P3_lp P1' P1_lp' va1 va2 vl1 vl2 : ℕ}
    (hU : 1 ≤ U) (hc1 : 1 ≤ c1) (heb : eb ≤ 2) (hlp_drop : 1 ≤ lp_drop) (hw_drop : w0' + 1 = w0)
    (hS : P1 + P3 + eb = w0 + w1 + w2 + U + c1)
    (hR : rr0 + rr1 + rr2 = 2 * U + c1 + lp_fr + (P1_lp + P3_lp))
    (hP1_ge : w0 ≤ P1) (hP3_ge : w1 + va1 + va2 ≤ P3)
    (hP1' : P1' + 1 = P1 + va1 + va2) (hP1_lp' : P1_lp' ≤ P1_lp + vl1 + vl2)
    (hva1 : va1 ≤ 1) (hva2 : va2 ≤ 1)
    (hv1b : 2 * vl1 ≤ lp_fr + eb) (hv2b : 2 * vl2 ≤ lp_fr + eb)
    (hnf : ¬ (P1_lp' ≤ rr0 + 1 + lp_drop + rr2 ∧
      P1' + P1_lp' ≤ rr0 + 1 + lp_drop + rr2 + w0' + w2 ∧
      2 * P1' + P1_lp' ≤ rr0 + 1 + lp_drop + rr2 + c1 + 2 * (w0' + w2))) :
    P3_lp ≤ rr1 + rr2 ∧ P3 + P3_lp ≤ rr1 + rr2 + w1 + w2 ∧
    2 * P3 + P3_lp ≤ rr1 + rr2 + c1 + 2 * (w1 + w2) := by
  rcases not_and_or.mp hnf with h1 | h23
  · clear * - hU hc1 heb hlp_drop hw_drop hS hR hP1_ge hP3_ge hP1' hP1_lp' hva1 hva2 hv1b hv2b h1; omega
  · rcases not_and_or.mp h23 with h2 | h3
    · clear * - hU hc1 heb hlp_drop hw_drop hS hR hP1_ge hP3_ge hP1' hP1_lp' hva1 hva2 hv1b hv2b h2; omega
    · clear * - hU hc1 heb hlp_drop hw_drop hS hR hP1_ge hP3_ge hP1' hP1_lp' hva1 hva2 hv1b hv2b h3; omega

private lemma s2b_wlp_max_T {p q t U_unlp c1 M e2 w2 eb_sh lp_fr S3_len e1 w0 : ℕ}
    {rest_other S3_fix free : List (ℕ × ℕ)} {out_lps : List ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hU : 1 ≤ U_unlp) (hc1 : 1 ≤ c1)
    (heb_le2 : eb_sh ≤ 2)
    (hM4 : 4 ≤ M) (hM_lt : M < p + q - 1) (he2_eq : e2 = max 1 (M - t))
    (he_bounds : 1 ≤ max 1 (M - q) ∧ max 1 (M - q) ≤ min (p - e2) (M - e2 - 1) ∧
      min (p - e2) (M - e2 - 1) ≤ M - e2 - 1 ∧ min (p - e2) (M - e2 - 1) + e2 ≤ p)
    (hrest_23 : ∀ u ∈ rest_other, u.1 = 2 ∨ u.1 = 3)
    (hS3_len : S3_len = (rest_other.map (fun u => u.1 - 2)).sum)
    (hS_eq : (rest_other.map (fun u => u.1 - 2)).sum + eb_sh = out_lps.length + U_unlp + c1)
    (hR_tot : p + q + t = 2 * M + (out_lps.map (2 + ·)).sum + 2 * U_unlp + c1 +
      (lp_fr + (rest_other.map Prod.snd).sum))
    (hl_bounds : ∀ u ∈ rest_other, u.2 ≤ 2 * eb_sh + lp_fr ∧ 1 + u.2 ≤ 2 * eb_sh + lp_fr ∧
      u.2 ≤ eb_sh + lp_fr ∧ 2 * u.2 ≤ lp_fr + eb_sh)
    (hm_eq : w2 + (out_lps.drop w2).length = out_lps.length)
    (hout2_le : ((out_lps.take w2).map (2 + ·)).sum ≤ t - (M - e2))
    (hS3_free_ms : (S3_fix : Multiset (ℕ × ℕ)) + (free : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)))
    (hS3_fix_sum_a : ∀ k ≤ (out_lps.drop w2).length, ((S3_fix.take k).map (fun u => u.1 - 2)).sum = k)
    (hS3_drop_sum_a : ∀ k ≤ (out_lps.drop w2).length,
      ((S3_fix.drop k).map (fun u => u.1 - 2)).sum = (out_lps.drop w2).length - k)
    (hval : S2bWlpValid p q M e2 rest_other.length (out_lps.drop w2) e1 w0)
    (hex : S2bWlpEx1 p c1 e2 w2 (t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum)
      (out_lps.drop w2) S3_fix free e1 w0) :
    ∃ T Tc : List (ℕ × ℕ), T.length = (e1 - 1) - w0 ∧
      (T : Multiset (ℕ × ℕ)) + (Tc : Multiset (ℕ × ℕ)) = (free : Multiset (ℕ × ℕ)) ∧
      S2bWlpGood1 p c1 e2 w2 (t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum)
        (out_lps.drop w2) S3_fix e1 w0 T ∧
      (S2bWlpGood3 q c1 M e2 w2 (t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum)
        (out_lps.drop w2) S3_fix e1 w0 Tc ∨
       (∀ u ∈ T, ∀ v ∈ Tc, 2 * (v.1 - 2) + v.2 ≤ 2 * (u.1 - 2) + u.2)) := by
  let rr2 := t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum
  let rem_out := out_lps.drop w2
  let HasGe (W : ℕ) : Prop :=
    ∃ W' ≥ W, ∃ T Tc : List (ℕ × ℕ), T.length = (e1 - 1) - w0 ∧
      (T : Multiset (ℕ × ℕ)) + (Tc : Multiset (ℕ × ℕ)) = (free : Multiset (ℕ × ℕ)) ∧
      S2bWlpGood1 p c1 e2 w2 rr2 rem_out S3_fix e1 w0 T ∧
      2 * (T.map (fun u => u.1 - 2)).sum + (T.map Prod.snd).sum = W'
  have hGe0 : HasGe 0 := by
    rcases hex with ⟨T, Tc, hl, hms, hg⟩; exact ⟨_, Nat.zero_le _, T, Tc, hl, hms, hg, rfl⟩
  let W_cap := 2 * (free.map (fun u => u.1 - 2)).sum + (free.map Prod.snd).sum
  rcases nat_exists_max_in HasGe (Nat.zero_le W_cap) hGe0 with
    ⟨W, _, _, ⟨W', hW'_ge, T, Tc, hT_len, hT_ms, hG1, hW'_eq⟩, hW_max⟩
  have hW_eq : W' = W := by
    by_contra hne
    have hle : W' ≤ W_cap := by
      have h1 := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map (fun u => u.1 - 2)).sum) hT_ms
      have h2 := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map Prod.snd).sum) hT_ms
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe] at h1 h2; omega
    exact hW_max (by omega) ⟨W', by omega, T, Tc, hT_len, hT_ms, hG1, hW'_eq⟩
  rw [hW_eq] at hW'_eq
  refine ⟨T, Tc, hT_len, hT_ms, hG1, ?_⟩
  by_cases hsw : ∃ u ∈ T, ∃ v ∈ Tc, 2 * (u.1 - 2) + u.2 < 2 * (v.1 - 2) + v.2
  · left
    rcases hsw with ⟨u, hu, v, hv, hlt_uv⟩
    rcases list_extract_mem hu with ⟨T', hT'_len, hT_m⟩
    rcases list_extract_mem hv with ⟨Tc', _, hTc_m⟩
    have hms_sw : ((v :: T' : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) +
        ((u :: Tc' : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = (free : Multiset (ℕ × ℕ)) := by
      rw [← hT_ms, hT_m, hTc_m]
      simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    have hTa : (T'.map (fun x => x.1 - 2)).sum + (u.1 - 2) = (T.map (fun x => x.1 - 2)).sum := by
      have := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map (fun x => x.1 - 2)).sum) hT_m
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at this; omega
    have hTl : (T'.map Prod.snd).sum + u.2 = (T.map Prod.snd).sum := by
      have := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map Prod.snd).sum) hT_m
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at this; omega
    have hW_lt : W < W_cap := by
      have h1 := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map (fun x => x.1 - 2)).sum) hms_sw
      have h2 := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map Prod.snd).sum) hms_sw
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe,
        List.map_cons, List.sum_cons] at h1 h2; omega
    have hnf : ¬ S2bWlpGood1 p c1 e2 w2 rr2 rem_out S3_fix e1 w0 (v :: T') := fun hg =>
      hW_max hW_lt ⟨_, by simp only [List.map_cons, List.sum_cons]; omega, v :: T', u :: Tc',
        by simp; omega, hms_sw, hg, rfl⟩
    have hv_in : v ∈ rest_other := by
      have : v ∈ (free : Multiset (ℕ × ℕ)) := by rw [← hT_ms]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hv))
      exact Multiset.mem_coe.mp (by rw [← hS3_free_ms]; exact Multiset.mem_add.mpr (Or.inr this))
    have hvb := hl_bounds v hv_in; have hv23 := hrest_23 v hv_in
    rcases s2b_wlp_sums hp2 hpq hqt hM4 hM_lt he2_eq he_bounds hS3_len hR_tot hout2_le
      hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval hT_ms with ⟨hrr_sum, hP_tot, hPlp_tot, hP1_ge, hP3_ge⟩
    have hS_a : ((S3_fix.take w0 ++ T).map (fun x => x.1 - 2)).sum +
        ((S3_fix.drop w0 ++ Tc).map (fun x => x.1 - 2)).sum + eb_sh =
        w0 + ((out_lps.drop w2).length - w0) + w2 + U_unlp + c1 := by
      have hw0_m := hval.2.2.1; clear * - hS_eq hS3_len hP_tot hm_eq hw0_m; omega
    have hR_a := hPlp_tot ▸ hrr_sum
    have hP1'_le : ((S3_fix.take w0 ++ v :: T').map (fun x => x.1 - 2)).sum ≤
        ((S3_fix.take w0 ++ T).map (fun x => x.1 - 2)).sum + (v.1 - 2) := by
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; clear * - hTa; omega
    have hP1_lp'_le : ((S3_fix.take w0 ++ v :: T').map Prod.snd).sum ≤
        ((S3_fix.take w0 ++ T).map Prod.snd).sum + v.2 := by
      simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; clear * - hTl; omega
    dsimp only [S2bWlpGood1, S2bWlpGood3, rr2, rem_out] at hnf ⊢
    exact s2b_wlp_good3_of_fail_add hU hc1 heb_le2 hS_a hR_a hP1_ge hP3_ge
      hP1'_le hP1_lp'_le (by clear * - hv23; omega) hvb hnf
  · right; push Not at hsw; exact hsw

private lemma s2b_wlp_step_w0_up {p q t U_unlp c1 M e2 w2 S3_len e1 w0 : ℕ}
    {W0 W1 : ℕ × ℕ} {rest_other S3_fix free : List (ℕ × ℕ)} {out_lps : List ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hU : 1 ≤ U_unlp) (hc1 : 1 ≤ c1)
    (hM4 : 4 ≤ M) (hM_lt : M < p + q - 1) (he2_eq : e2 = max 1 (M - t))
    (hL_eq : rest_other.length = M - 2 - e2)
    (he_bounds : 1 ≤ max 1 (M - q) ∧ max 1 (M - q) ≤ min (p - e2) (M - e2 - 1) ∧
      min (p - e2) (M - e2 - 1) ≤ M - e2 - 1 ∧ min (p - e2) (M - e2 - 1) + e2 ≤ p)
    (hrest_23 : ∀ u ∈ rest_other, u.1 = 2 ∨ u.1 = 3)
    (hout_bound : ∀ lp ∈ out_lps, lp ≤ W0.2 + 1 ∧ lp ≤ W1.2 + 1)
    (h3_bound : ∀ u ∈ rest_other, u.1 = 3 → u.2 ≤ W0.2 ∧ u.2 ≤ W1.2)
    (hS3_len : S3_len = (rest_other.map (fun u => u.1 - 2)).sum)
    (hS_eq : (rest_other.map (fun u => u.1 - 2)).sum + ((W0.1 - 3) + (W1.1 - 3)) = out_lps.length + U_unlp + c1)
    (hR_tot : p + q + t = 2 * M + (out_lps.map (2 + ·)).sum + 2 * U_unlp + c1 +
      ((W0.2 + W1.2) + (rest_other.map Prod.snd).sum))
    (_h2eb_lp_ge2 : 2 ≤ 2 * ((W0.1 - 3) + (W1.1 - 3)) + (W0.2 + W1.2))
    (hw2_le : w2 ≤ out_lps.length)
    (hm_eq : w2 + (out_lps.drop w2).length = out_lps.length)
    (hout2_le : ((out_lps.take w2).map (2 + ·)).sum ≤ t - (M - e2))
    (hS3_fix_len : S3_fix.length = (out_lps.drop w2).length)
    (hfree_len : free.length = rest_other.length - (out_lps.drop w2).length)
    (hS3_free_ms : (S3_fix : Multiset (ℕ × ℕ)) + (free : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)))
    (hS3_fix_3 : ∀ u ∈ S3_fix, u.1 = 3)
    (hS3_fix_in : ∀ u ∈ S3_fix, u ∈ rest_other)
    (hS3_fix_sum_a : ∀ k ≤ (out_lps.drop w2).length, ((S3_fix.take k).map (fun u => u.1 - 2)).sum = k)
    (hS3_drop_sum_a : ∀ k ≤ (out_lps.drop w2).length,
      ((S3_fix.drop k).map (fun u => u.1 - 2)).sum = (out_lps.drop w2).length - k)
    (hval : S2bWlpValid p q M e2 rest_other.length (out_lps.drop w2) e1 w0)
    (hval_up : S2bWlpValid p q M e2 rest_other.length (out_lps.drop w2) e1 (w0 + 1))
    (hnf_up : ¬ S2bWlpEx1 p c1 e2 w2 (t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum)
      (out_lps.drop w2) S3_fix free e1 (w0 + 1))
    (hmax : ∃ T Tc : List (ℕ × ℕ), T.length = (e1 - 1) - w0 ∧
      (T : Multiset (ℕ × ℕ)) + (Tc : Multiset (ℕ × ℕ)) = (free : Multiset (ℕ × ℕ)) ∧
      S2bWlpGood1 p c1 e2 w2 (t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum)
        (out_lps.drop w2) S3_fix e1 w0 T ∧
      (S2bWlpGood3 q c1 M e2 w2 (t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum)
        (out_lps.drop w2) S3_fix e1 w0 Tc ∨
       (∀ u ∈ T, ∀ v ∈ Tc, 2 * (v.1 - 2) + v.2 ≤ 2 * (u.1 - 2) + u.2))) :
    S2bWlpGoal p q t c1 M e2 rest_other out_lps := by
  let rr2 := t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum
  let rem_out := out_lps.drop w2
  rcases hmax with ⟨T, Tc, hT_len, hT_ms, hG1, hG3_or_sw⟩
  rcases hG3_or_sw with hG3 | hsw
  · exact s2b_wlp_done hp2 hpq hqt hM4 hM_lt he2_eq hL_eq he_bounds hw2_le hout2_le
      hS3_fix_len hfree_len hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval hT_len hT_ms hG1 hG3
  · have hT_pos : 1 ≤ T.length := by have := hval_up.2.2.2.1; clear * - hT_len this; omega
    have hT_ne : T ≠ [] := List.ne_nil_of_length_pos hT_pos
    have hw0_lt : w0 < (out_lps.drop w2).length := by have := hval_up.2.2.1; clear * - this; omega
    rcases s2b_wlp_sums hp2 hpq hqt hM4 hM_lt he2_eq he_bounds hS3_len hR_tot hout2_le
      hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval hT_ms with ⟨hrr_sum, hP_tot, hPlp_tot, hP1_ge, hP3_ge⟩
    have hrr0_drop : p - (e1 + e2) - (((out_lps.drop w2).take (w0 + 1)).map (2 + ·)).sum +
        (2 + (out_lps.drop w2)[w0]'hw0_lt) = p - (e1 + e2) - (((out_lps.drop w2).take w0).map (2 + ·)).sum := by
      have htk := congrArg (fun l => (l.map (2 + ·)).sum) (List.take_succ_eq_append_getElem hw0_lt)
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at htk
      have := hval_up.2.2.2.2.2.1; clear * - htk this; omega
    have hS3_tk := List.take_succ_eq_append_getElem (by rw [hS3_fix_len]; exact hw0_lt : w0 < S3_fix.length)
    have hxnew_3 : (S3_fix[w0]'(by rw [hS3_fix_len]; exact hw0_lt)).1 = 3 := hS3_fix_3 _ (List.getElem_mem _)
    have hxnew_l : (S3_fix[w0]'(by rw [hS3_fix_len]; exact hw0_lt)).2 ≤ W0.2 ∧
        (S3_fix[w0]'(by rw [hS3_fix_len]; exact hw0_lt)).2 ≤ W1.2 :=
      h3_bound _ (hS3_fix_in _ (List.getElem_mem _)) hxnew_3
    have hlp_add_b : (out_lps.drop w2)[w0]'hw0_lt ≤ W0.2 + 1 ∧ (out_lps.drop w2)[w0]'hw0_lt ≤ W1.2 + 1 :=
      hout_bound _ (List.mem_of_mem_drop (List.getElem_mem hw0_lt))
    have hS3_tk_a := congrArg (fun l => (l.map (fun u => u.1 - 2)).sum) hS3_tk
    have hS3_tk_l := congrArg (fun l => (l.map Prod.snd).sum) hS3_tk
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hxnew_3] at hS3_tk_a
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hS3_tk_l
    have hfail_u : ∀ u ∈ T,
        ∃ T' : List (ℕ × ℕ),
          (T'.map (fun x => x.1 - 2)).sum + (u.1 - 2) = (T.map (fun x => x.1 - 2)).sum ∧
          (T'.map Prod.snd).sum + u.2 = (T.map Prod.snd).sum ∧
          ¬ S2bWlpGood1 p c1 e2 w2 rr2 rem_out S3_fix e1 (w0 + 1) T' := by
      intro u hu
      rcases list_extract_mem hu with ⟨T', hT'_len, hT_m⟩
      have hms' : (T' : Multiset (ℕ × ℕ)) + ((u :: Tc : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = (free : Multiset (ℕ × ℕ)) := by
        rw [← hT_ms, hT_m]; simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
      have ha : (T'.map (fun x => x.1 - 2)).sum + (u.1 - 2) = (T.map (fun x => x.1 - 2)).sum := by
        have := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map (fun x => x.1 - 2)).sum) hT_m
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at this; omega
      have hl : (T'.map Prod.snd).sum + u.2 = (T.map Prod.snd).sum := by
        have := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map Prod.snd).sum) hT_m
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at this; omega
      exact ⟨T', ha, hl, fun hg => hnf_up ⟨T', u :: Tc, by clear * - hT'_len hT_len hval_up; omega, hms', hg⟩⟩
    have hG3 : S2bWlpGood3 q c1 M e2 w2 rr2 rem_out S3_fix e1 w0 Tc := by
      have hS_a : ((S3_fix.take w0 ++ T).map (fun x => x.1 - 2)).sum +
          ((S3_fix.drop w0 ++ Tc).map (fun x => x.1 - 2)).sum + ((W0.1 - 3) + (W1.1 - 3)) =
          w0 + ((out_lps.drop w2).length - w0) + w2 + U_unlp + c1 := by
        have hw0_m := hval.2.2.1; clear * - hS_eq hS3_len hP_tot hm_eq hw0_m; omega
      have hR_a := hPlp_tot ▸ hrr_sum
      by_cases hT3 : ∃ u ∈ T, u.1 = 3
      · rcases hT3 with ⟨u, hu, hu3⟩
        rcases hfail_u u hu with ⟨T', hTa, hTl, hnf⟩
        have hfix_a := hS3_fix_sum_a w0 hval.2.2.1
        dsimp only [S2bWlpGood1, S2bWlpGood3, rr2, rem_out] at hnf ⊢
        exact s2b_wlp_good3_of_fail_w0_up hU hc1 hS_a hR_a hrr0_drop hxnew_l hlp_add_b hP1_ge hP3_ge
          (Or.inl ⟨by simp only [List.map_append, List.sum_append]; clear * - hfix_a hTa hu3; omega,
            by simp only [List.map_append, List.sum_append]; clear * - hS3_tk_a hTa hu3; omega,
            by simp only [List.map_append, List.sum_append]; clear * - hS3_tk_l hTl; omega⟩) hnf
      · push Not at hT3
        rcases List.exists_mem_of_ne_nil T hT_ne with ⟨u, hu⟩
        have hu_in : u ∈ rest_other := Multiset.mem_coe.mp (by
          rw [← hS3_free_ms]; exact Multiset.mem_add.mpr (Or.inr (by rw [← hT_ms]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hu)))))
        have hu2 : u.1 = 2 := by
          rcases hrest_23 u hu_in with h2 | h3
          · exact h2
          · exact absurd h3 (hT3 u hu)
        rcases hfail_u u hu with ⟨T', hTa, hTl, hnf⟩
        by_cases hTc3 : ∃ v ∈ Tc, v.1 = 3
        · rcases hTc3 with ⟨v, hv, hv3⟩
          have hu_l2 : 2 ≤ u.2 := by have := hsw u hu v hv; rw [hu2, hv3] at this; omega
          dsimp only [S2bWlpGood1, S2bWlpGood3, rr2, rem_out] at hnf ⊢
          exact s2b_wlp_good3_of_fail_w0_up hU hc1 hS_a hR_a hrr0_drop hxnew_l hlp_add_b hP1_ge hP3_ge
            (Or.inr (Or.inl ⟨by simp only [List.map_append, List.sum_append]; clear * - hS3_tk_a hTa hu2; omega,
              by simp only [List.map_append, List.sum_append]; clear * - hS3_tk_l hTl hu_l2; omega⟩)) hnf
        · push Not at hTc3
          have hall2_sum0 : ∀ l : List (ℕ × ℕ), (∀ x ∈ l, x.1 = 2) → (l.map (fun x => x.1 - 2)).sum = 0 := by
            intro l hl; induction l with | nil => simp | cons a tl iht =>
              simp [hl a (by simp), iht (fun x hx => hl x (List.mem_cons_of_mem _ hx))]
          have hT_a0 : (T.map (fun x => x.1 - 2)).sum = 0 := hall2_sum0 T (fun x hx => by
            have hx_in : x ∈ rest_other := Multiset.mem_coe.mp (by
              rw [← hS3_free_ms]; exact Multiset.mem_add.mpr (Or.inr (by rw [← hT_ms]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hx)))))
            rcases hrest_23 x hx_in with h2 | h3
            · exact h2
            · exact absurd h3 (hT3 x hx))
          have hP1_eq : ((S3_fix.take w0 ++ T).map (fun x => x.1 - 2)).sum = w0 := by
            rw [List.map_append, List.sum_append, hS3_fix_sum_a w0 hval.2.2.1, hT_a0, add_zero]
          have hTc_a0 : (Tc.map (fun x => x.1 - 2)).sum = 0 := hall2_sum0 Tc (fun v hv => by
            have hv_in : v ∈ rest_other := Multiset.mem_coe.mp (by
              rw [← hS3_free_ms]; exact Multiset.mem_add.mpr (Or.inr (by rw [← hT_ms]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hv)))))
            rcases hrest_23 v hv_in with h2 | h3
            · exact h2
            · exact absurd h3 (hTc3 v hv))
          have hP3_eq : ((S3_fix.drop w0 ++ Tc).map (fun x => x.1 - 2)).sum = (out_lps.drop w2).length - w0 := by
            rw [List.map_append, List.sum_append, hS3_drop_sum_a w0 hval.2.2.1, hTc_a0, add_zero]
          dsimp only [S2bWlpGood1, S2bWlpGood3, rr2, rem_out] at hnf ⊢
          exact s2b_wlp_good3_of_fail_w0_up hU hc1 hS_a hR_a hrr0_drop hxnew_l hlp_add_b hP1_ge hP3_ge
            (Or.inr (Or.inr ⟨by simp only [List.map_append, List.sum_append]; clear * - hS3_tk_a hTa hu2; omega,
              by simp only [List.map_append, List.sum_append]; clear * - hS3_tk_l hTl; omega, hP1_eq, hP3_eq⟩)) hnf
    exact s2b_wlp_done hp2 hpq hqt hM4 hM_lt he2_eq hL_eq he_bounds hw2_le hout2_le
      hS3_fix_len hfree_len hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval hT_len hT_ms hG1 hG3

private lemma s2b_wlp_step_e1_up {p q t U_unlp c1 M e2 w2 eb_sh lp_fr S3_len e1 w0 : ℕ}
    {rest_other S3_fix free : List (ℕ × ℕ)} {out_lps : List ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hU : 1 ≤ U_unlp) (hc1 : 1 ≤ c1)
    (heb_le2 : eb_sh ≤ 2)
    (hM4 : 4 ≤ M) (hM_lt : M < p + q - 1) (he2_eq : e2 = max 1 (M - t))
    (hL_eq : rest_other.length = M - 2 - e2)
    (he_bounds : 1 ≤ max 1 (M - q) ∧ max 1 (M - q) ≤ min (p - e2) (M - e2 - 1) ∧
      min (p - e2) (M - e2 - 1) ≤ M - e2 - 1 ∧ min (p - e2) (M - e2 - 1) + e2 ≤ p)
    (hrest_23 : ∀ u ∈ rest_other, u.1 = 2 ∨ u.1 = 3)
    (hS3_len : S3_len = (rest_other.map (fun u => u.1 - 2)).sum)
    (hS_eq : (rest_other.map (fun u => u.1 - 2)).sum + eb_sh = out_lps.length + U_unlp + c1)
    (hR_tot : p + q + t = 2 * M + (out_lps.map (2 + ·)).sum + 2 * U_unlp + c1 +
      (lp_fr + (rest_other.map Prod.snd).sum))
    (hl_bounds : ∀ u ∈ rest_other, u.2 ≤ 2 * eb_sh + lp_fr ∧ 1 + u.2 ≤ 2 * eb_sh + lp_fr ∧
      u.2 ≤ eb_sh + lp_fr ∧ 2 * u.2 ≤ lp_fr + eb_sh)
    (hw2_le : w2 ≤ out_lps.length)
    (hm_eq : w2 + (out_lps.drop w2).length = out_lps.length)
    (hout2_le : ((out_lps.take w2).map (2 + ·)).sum ≤ t - (M - e2))
    (hS3_fix_len : S3_fix.length = (out_lps.drop w2).length)
    (hfree_len : free.length = rest_other.length - (out_lps.drop w2).length)
    (hS3_free_ms : (S3_fix : Multiset (ℕ × ℕ)) + (free : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)))
    (hS3_fix_sum_a : ∀ k ≤ (out_lps.drop w2).length, ((S3_fix.take k).map (fun u => u.1 - 2)).sum = k)
    (hS3_drop_sum_a : ∀ k ≤ (out_lps.drop w2).length,
      ((S3_fix.drop k).map (fun u => u.1 - 2)).sum = (out_lps.drop w2).length - k)
    (hval : S2bWlpValid p q M e2 rest_other.length (out_lps.drop w2) e1 w0)
    (hval_up : S2bWlpValid p q M e2 rest_other.length (out_lps.drop w2) (e1 + 1) w0)
    (hnf_up : ¬ S2bWlpEx1 p c1 e2 w2 (t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum)
      (out_lps.drop w2) S3_fix free (e1 + 1) w0)
    (hmax : ∃ T Tc : List (ℕ × ℕ), T.length = (e1 - 1) - w0 ∧
      (T : Multiset (ℕ × ℕ)) + (Tc : Multiset (ℕ × ℕ)) = (free : Multiset (ℕ × ℕ)) ∧
      S2bWlpGood1 p c1 e2 w2 (t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum)
        (out_lps.drop w2) S3_fix e1 w0 T ∧
      (S2bWlpGood3 q c1 M e2 w2 (t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum)
        (out_lps.drop w2) S3_fix e1 w0 Tc ∨
       (∀ u ∈ T, ∀ v ∈ Tc, 2 * (v.1 - 2) + v.2 ≤ 2 * (u.1 - 2) + u.2))) :
    S2bWlpGoal p q t c1 M e2 rest_other out_lps := by
  let rr2 := t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum
  let rem_out := out_lps.drop w2
  rcases hmax with ⟨T, Tc, hT_len, hT_ms, hG1, hG3_or_sw⟩
  rcases hG3_or_sw with hG3 | _hsw
  · exact s2b_wlp_done hp2 hpq hqt hM4 hM_lt he2_eq hL_eq he_bounds hw2_le hout2_le
      hS3_fix_len hfree_len hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval hT_len hT_ms hG1 hG3
  · rcases s2b_wlp_sums hp2 hpq hqt hM4 hM_lt he2_eq he_bounds hS3_len hR_tot hout2_le
      hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval hT_ms with ⟨hrr_sum, hP_tot, hPlp_tot, hP1_ge, _hP3_ge⟩
    have hTc_len : 1 ≤ Tc.length := by
      have hcard_T := congrArg Multiset.card hT_ms
      simp only [Multiset.card_add, Multiset.coe_card, hT_len, hfree_len] at hcard_T
      dsimp only [S2bWlpValid] at hval hval_up
      clear * - hcard_T hval hval_up hL_eq he_bounds; omega
    have hTc_ne : Tc ≠ [] := List.ne_nil_of_length_pos hTc_len
    rcases List.exists_mem_of_ne_nil Tc hTc_ne with ⟨v, hv⟩
    rcases list_extract_mem hv with ⟨Tc', _, hTc_m⟩
    have hms' : ((v :: T : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) +
        (Tc' : Multiset (ℕ × ℕ)) = (free : Multiset (ℕ × ℕ)) := by
      rw [← hT_ms, hTc_m]; simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
    have hnf : ¬ S2bWlpGood1 p c1 e2 w2 rr2 rem_out S3_fix (e1 + 1) w0 (v :: T) := fun hg =>
      hnf_up ⟨v :: T, Tc', by simp [hT_len]; dsimp only [S2bWlpValid] at hval; clear * - hval he_bounds; omega, hms', hg⟩
    have hrr0_drop : p - (e1 + 1 + e2) - (((out_lps.drop w2).take w0).map (2 + ·)).sum + 1 =
        p - (e1 + e2) - (((out_lps.drop w2).take w0).map (2 + ·)).sum := by
      dsimp only [S2bWlpValid] at hval hval_up; clear * - hval hval_up he_bounds; omega
    have hv_in : v ∈ rest_other := Multiset.mem_coe.mp (by
      rw [← hS3_free_ms]; exact Multiset.mem_add.mpr (Or.inr (by rw [← hT_ms]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hv)))))
    have hvb := hl_bounds v hv_in; have hv23 := hrest_23 v hv_in
    have hP3_ge_v : (out_lps.drop w2).length - w0 + (v.1 - 2) ≤
        ((S3_fix.drop w0 ++ Tc).map (fun x => x.1 - 2)).sum := by
      have hv_le : v.1 - 2 ≤ (Tc.map (fun x => x.1 - 2)).sum :=
        List.le_sum_of_mem (List.mem_map.mpr ⟨v, hv, rfl⟩)
      rw [List.map_append, List.sum_append, hS3_drop_sum_a w0 hval.2.2.1]; omega
    have hG3 : S2bWlpGood3 q c1 M e2 w2 rr2 rem_out S3_fix e1 w0 Tc := by
      have hS_a : ((S3_fix.take w0 ++ T).map (fun x => x.1 - 2)).sum +
          ((S3_fix.drop w0 ++ Tc).map (fun x => x.1 - 2)).sum + eb_sh =
          w0 + ((out_lps.drop w2).length - w0) + w2 + U_unlp + c1 := by
        have hw0_m := hval.2.2.1; clear * - hS_eq hS3_len hP_tot hm_eq hw0_m; omega
      have hR_a := hPlp_tot ▸ hrr_sum
      have hP1'_eq : ((S3_fix.take w0 ++ v :: T).map (fun x => x.1 - 2)).sum =
          ((S3_fix.take w0 ++ T).map (fun x => x.1 - 2)).sum + (v.1 - 2) := by
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; clear * -; omega
      have hP1_lp'_eq : ((S3_fix.take w0 ++ v :: T).map Prod.snd).sum =
          ((S3_fix.take w0 ++ T).map Prod.snd).sum + v.2 := by
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]; clear * -; omega
      dsimp only [S2bWlpGood1, S2bWlpGood3, rr2, rem_out] at hnf ⊢
      exact s2b_wlp_good3_of_fail_e1_up hU hc1 heb_le2 hS_a hR_a
        hP1_ge hP3_ge_v hrr0_drop hP1'_eq hP1_lp'_eq (by clear * - hv23; omega) hvb hnf
    exact s2b_wlp_done hp2 hpq hqt hM4 hM_lt he2_eq hL_eq he_bounds hw2_le hout2_le
      hS3_fix_len hfree_len hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval hT_len hT_ms hG1 hG3

private lemma s2b_wlp_m_eq_L {p q t U_unlp c1 M e2 w2 L_max estar S3_len : ℕ}
    {W0 W1 : ℕ × ℕ} {rest_other S3_fix free : List (ℕ × ℕ)} {out_lps : List ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hU : 1 ≤ U_unlp) (hc1 : 1 ≤ c1)
    (hW0_3 : 3 ≤ W0.1) (hW0_4 : W0.1 ≤ 4) (hW1_3 : 3 ≤ W1.1) (hW1_4 : W1.1 ≤ 4)
    (hM4 : 4 ≤ M) (hM_lt : M < p + q - 1) (he2_eq : e2 = max 1 (M - t))
    (hL_eq : rest_other.length = M - 2 - e2)
    (he_bounds : 1 ≤ max 1 (M - q) ∧ max 1 (M - q) ≤ min (p - e2) (M - e2 - 1) ∧
      min (p - e2) (M - e2 - 1) ≤ M - e2 - 1 ∧ min (p - e2) (M - e2 - 1) + e2 ≤ p)
    (hout_pos : ∀ lp ∈ out_lps, 1 ≤ lp)
    (hout_bound : ∀ lp ∈ out_lps, lp ≤ W0.2 + 1 ∧ lp ≤ W1.2 + 1)
    (h3_bound : ∀ u ∈ rest_other, u.1 = 3 → u.2 ≤ W0.2 ∧ u.2 ≤ W1.2)
    (hS3_len : S3_len = (rest_other.map (fun u => u.1 - 2)).sum)
    (hS3_le_L : S3_len ≤ rest_other.length)
    (hS_eq : (rest_other.map (fun u => u.1 - 2)).sum + ((W0.1 - 3) + (W1.1 - 3)) = out_lps.length + U_unlp + c1)
    (hR_tot : p + q + t = 2 * M + (out_lps.map (2 + ·)).sum + 2 * U_unlp + c1 +
      ((W0.2 + W1.2) + (rest_other.map Prod.snd).sum))
    (hL_max_ge : ∀ lp ∈ out_lps, lp ≤ L_max) (_hL_max_1 : 1 ≤ L_max)
    (hL_max_b : L_max ≤ W0.2 + 1 ∧ L_max ≤ W1.2 + 1)
    (hw2_le : w2 ≤ out_lps.length) (hm_eq : w2 + (out_lps.drop w2).length = out_lps.length)
    (hout2_le : ((out_lps.take w2).map (2 + ·)).sum ≤ t - (M - e2))
    (hS3_fix_len : S3_fix.length = (out_lps.drop w2).length)
    (hfree_len : free.length = rest_other.length - (out_lps.drop w2).length)
    (hS3_free_ms : (S3_fix : Multiset (ℕ × ℕ)) + (free : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)))
    (hS3_fix_3 : ∀ u ∈ S3_fix, u.1 = 3) (hS3_fix_in : ∀ u ∈ S3_fix, u ∈ rest_other)
    (hS3_fix_sum_a : ∀ k ≤ (out_lps.drop w2).length, ((S3_fix.take k).map (fun u => u.1 - 2)).sum = k)
    (hS3_drop_sum_a : ∀ k ≤ (out_lps.drop w2).length,
      ((S3_fix.drop k).map (fun u => u.1 - 2)).sum = (out_lps.drop w2).length - k)
    (hestar_lo : max 1 (M - q) ≤ estar) (hestar_hi : estar ≤ min (p - e2) (M - e2 - 1))
    (hmf_star : prefixFitCnt (out_lps.drop w2) (p - (estar + e2)) ≤ estar - 1)
    (hmf_prev : max 1 (M - q) < estar →
      ¬ prefixFitCnt (out_lps.drop w2) (p - (estar - 1 + e2)) ≤ estar - 1 - 1)
    (hpk_star : (((out_lps.drop w2).drop (prefixFitCnt (out_lps.drop w2) (p - (estar + e2)))).map (2 + ·)).sum ≤
      q - (e2 + (M - e2 - estar)))
    (hm_L : (out_lps.drop w2).length = rest_other.length) :
    S2bWlpGoal p q t c1 M e2 rest_other out_lps := by
  let rem_out := out_lps.drop w2
  let m := rem_out.length
  let rr2 := t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum
  let lp_fr := W0.2 + W1.2
  let base_lp := (rest_other.map Prod.snd).sum
  let e1_lo := max 1 (M - q)
  let e1_hi := min (p - e2) (M - e2 - 1)
  have htight : (W0.1 - 3) + (W1.1 - 3) = 2 ∧ U_unlp = 1 ∧ c1 = 1 ∧ w2 = 0 ∧ free = [] := by
    have hf0 : free = [] := List.eq_nil_of_length_eq_zero (by rw [hfree_len, hm_L]; omega)
    refine ⟨?_, ?_, ?_, ?_, hf0⟩ <;>
      (clear * - hU hc1 hW0_3 hW0_4 hW1_3 hW1_4 hm_eq hS_eq hS3_len hS3_le_L hm_L; omega)
  have hS3_tot_lp : (S3_fix.map Prod.snd).sum = base_lp := by
    have h1 := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map Prod.snd).sum) hS3_free_ms
    rw [htight.2.2.2.2] at h1; simpa [base_lp] using h1
  have hL13_sum : ∀ k, ((S3_fix.take k).map Prod.snd).sum + ((S3_fix.drop k).map Prod.snd).sum = base_lp := by
    intro k
    have h1 := congrArg (fun l => (l.map Prod.snd).sum) (List.take_append_drop k S3_fix)
    simp only [List.map_append, List.sum_append, hS3_tot_lp] at h1; exact h1
  have hrr_sum_of : ∀ e1 w0, e1_lo ≤ e1 → e1 ≤ e1_hi →
      ((rem_out.take w0).map (2 + ·)).sum ≤ p - (e1 + e2) →
      ((rem_out.drop w0).map (2 + ·)).sum ≤ q - (e2 + (M - e2 - e1)) →
      (p - (e1 + e2) - ((rem_out.take w0).map (2 + ·)).sum) +
      (q - (e2 + (M - e2 - e1)) - ((rem_out.drop w0).map (2 + ·)).sum) + rr2 = 3 + lp_fr + base_lp := by
    intro e1 w0 hlo hhi hc0 hc1'
    have hsp2 : (out_lps.map (2 + ·)).sum = ((out_lps.take w2).map (2 + ·)).sum + (rem_out.map (2 + ·)).sum := by
      have := congrArg (fun l => (l.map (2 + ·)).sum) (List.take_append_drop w2 out_lps)
      simp only [List.map_append, List.sum_append] at this; exact this.symm
    have hsp0 : (rem_out.map (2 + ·)).sum =
        ((rem_out.take w0).map (2 + ·)).sum + ((rem_out.drop w0).map (2 + ·)).sum := by
      have := congrArg (fun l => (l.map (2 + ·)).sum) (List.take_append_drop w0 rem_out)
      simp only [List.map_append, List.sum_append] at this; exact this.symm
    have heb := s2b_e_bounds_arith he2_eq he_bounds hlo hhi
    have hsum3 := heb.2.2.2.2.2.2.2
    dsimp only [rr2, lp_fr, base_lp]
    clear * - hsum3 hc0 hc1' hout2_le hsp2 hsp0 hR_tot htight; omega
  have hdiag : ∀ e, S2bWlpValid p q M e2 rest_other.length rem_out e (e - 1) →
      ((S3_fix.drop (e - 1)).map Prod.snd).sum ≤
        q - (e2 + (M - e2 - e)) - ((rem_out.drop (e - 1)).map (2 + ·)).sum + rr2 →
      S2bWlpGoal p q t c1 M e2 rest_other out_lps := by
    intro e
    induction e with
    | zero => intro hv _; have := hv.1; clear * - this he_bounds; omega
    | succ e ih =>
      intro hv hL3
      simp only [Nat.add_sub_cancel] at hv hL3
      have hrr := hrr_sum_of (e + 1) e hv.1 hv.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2
      by_cases hL1 : ((S3_fix.take e).map Prod.snd).sum ≤
          p - (e + 1 + e2) - ((rem_out.take e).map (2 + ·)).sum + rr2
      · exact s2b_wlp_done (T := []) (Tc := []) hp2 hpq hqt hM4 hM_lt he2_eq hL_eq he_bounds hw2_le hout2_le
          hS3_fix_len hfree_len hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hv (by simp) (by simp [htight.2.2.2.2])
          (by dsimp only [S2bWlpGood1]; rw [List.append_nil, hS3_fix_sum_a e hv.2.2.1]; dsimp only [rem_out, rr2] at hL1; clear * - hL1 hc1; omega)
          (by dsimp only [S2bWlpGood3]; rw [List.append_nil, hS3_drop_sum_a e hv.2.2.1]; dsimp only [rem_out, rr2] at hL3; clear * - hL3 hc1; omega)
      · have he_pos : 1 ≤ e := by
          by_contra h0; have he0 : e = 0 := by omega
          subst he0; simp at hL1
        have he_gt_lo : e1_lo < e + 1 := by
          by_contra hle; have heq : e + 1 = e1_lo := by have := hv.1; dsimp only [e1_lo] at hle ⊢; clear * - this hle; omega
          by_cases h1 : e1_lo = 1
          · clear * - heq h1 he_pos; omega
          · have hmq : e1_lo = M - q := by dsimp only [e1_lo] at h1 ⊢; clear * - h1; omega
            have hR1_0 : q - (e2 + (M - e2 - (e + 1))) = 0 := by clear * - heq hmq he_bounds; omega
            have hL1_le : ((S3_fix.take e).map Prod.snd).sum ≤ base_lp := by have := hL13_sum e; omega
            clear * - hrr hR1_0 hL1 hL1_le; omega
        have he_lt_m : e - 1 < m := by have := hv.2.2.1; dsimp only [m]; clear * - this he_pos; omega
        have htk_r := List.take_succ_eq_append_getElem (l := rem_out) (i := e - 1) he_lt_m
        rw [Nat.sub_add_cancel he_pos] at htk_r
        have hdp_r := List.drop_eq_getElem_cons (l := rem_out) (i := e - 1) he_lt_m
        rw [Nat.sub_add_cancel he_pos] at hdp_r
        have htk_r_s := congrArg (fun l => (l.map (2 + ·)).sum) htk_r
        have hdp_r_s := congrArg (fun l => (l.map (2 + ·)).sum) hdp_r
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at htk_r_s
        simp only [List.map_cons, List.sum_cons] at hdp_r_s
        have htk_s3 := List.take_succ_eq_append_getElem (l := S3_fix) (i := e - 1) (by rw [hS3_fix_len]; exact he_lt_m)
        rw [Nat.sub_add_cancel he_pos] at htk_s3
        have htk_s3_l := congrArg (fun l => (l.map Prod.snd).sum) htk_s3
        simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at htk_s3_l
        have hx_b : (S3_fix[e - 1]'(by rw [hS3_fix_len]; exact he_lt_m)).2 ≤ W0.2 ∧
            (S3_fix[e - 1]'(by rw [hS3_fix_len]; exact he_lt_m)).2 ≤ W1.2 :=
          h3_bound _ (hS3_fix_in _ (List.getElem_mem _)) (hS3_fix_3 _ (List.getElem_mem _))
        have hrem_b := hout_bound (rem_out[e - 1]'he_lt_m) (List.mem_of_mem_drop (List.getElem_mem he_lt_m))
        have hL13_e := hL13_sum e; have hL13_prev := hL13_sum (e - 1)
        have hR1_drop : q - (e2 + (M - e2 - e)) + 1 = q - (e2 + (M - e2 - (e + 1))) := by
          have hv1 := hv.1; have hv2 := hv.2.1; dsimp only [e1_lo] at he_gt_lo
          clear * - hv1 hv2 he_gt_lo he_bounds; omega
        have hR0_inc : p - (e + 1 + e2) ≤ p - (e + e2) := by
          have hv1 := hv.1; have hv2 := hv.2.1; dsimp only [e1_lo] at he_gt_lo
          clear * - hv1 hv2 he_gt_lo he_bounds; omega
        have hv_prev : S2bWlpValid p q M e2 rest_other.length rem_out e (e - 1) := by
          have hv2 := hv.2.1; have hc0_v := hv.2.2.2.2.2.1; have hc1_v := hv.2.2.2.2.2.2
          dsimp only [e1_lo] at he_gt_lo; dsimp only [m] at he_lt_m
          refine ⟨by clear * - he_gt_lo; omega, by clear * - hv2; omega,
            by clear * - he_lt_m; omega, le_rfl, by dsimp only [rem_out]; clear * - hm_L; omega,
            by clear * - hc0_v htk_r_s hR0_inc; omega, ?_⟩
          dsimp only [lp_fr] at hrr
          clear * - hc1_v hrr hL1 hL13_e hdp_r_s hrem_b hR1_drop; omega
        have hL3_prev : ((S3_fix.drop (e - 1)).map Prod.snd).sum ≤
            q - (e2 + (M - e2 - e)) - ((rem_out.drop (e - 1)).map (2 + ·)).sum + rr2 := by
          have hc0_v := hv.2.2.2.2.2.1; have hc1_v := hv.2.2.2.2.2.2; dsimp only [lp_fr] at hrr
          clear * - hc0_v hc1_v hrr hL1 hL13_e hL13_prev htk_s3_l hx_b hrem_b hdp_r_s hR1_drop; omega
        exact ih hv_prev hL3_prev
  let w0_star := prefixFitCnt rem_out (p - (estar + e2))
  have hc0_star := prefixFitCnt_sum_le rem_out (p - (estar + e2))
  change ((rem_out.drop w0_star).map (2 + ·)).sum ≤ q - (e2 + (M - e2 - estar)) at hpk_star
  by_cases hw_eq : w0_star = estar - 1
  · have hv_star : S2bWlpValid p q M e2 rest_other.length rem_out estar (estar - 1) := by
      refine ⟨hestar_lo, hestar_hi, by rw [← hw_eq]; exact prefixFitCnt_le_len _ _, le_rfl,
        by dsimp only [rem_out]; clear * - hm_L; omega, ?_, ?_⟩
      · rwa [← hw_eq]
      · rwa [← hw_eq]
    have hL3_star : ((S3_fix.drop (estar - 1)).map Prod.snd).sum ≤
        q - (e2 + (M - e2 - estar)) - ((rem_out.drop (estar - 1)).map (2 + ·)).sum + rr2 := by
      by_cases hlt : estar - 1 < m
      · have hw_lt : w0_star < rem_out.length := by change w0_star < m; rw [hw_eq]; exact hlt
        have hrem := prefixFitCnt_rem_lt rem_out (p - (estar + e2)) hw_lt
        have hlm := hL_max_ge (rem_out[w0_star]'hw_lt) (List.mem_of_mem_drop (List.getElem_mem _))
        have htk_eq : rem_out.take w0_star = rem_out.take (estar - 1) := congrArg rem_out.take hw_eq
        rw [htk_eq] at hrem
        have hrr := hrr_sum_of estar (estar - 1) hv_star.1 hv_star.2.1 hv_star.2.2.2.2.2.1 hv_star.2.2.2.2.2.2
        have hL_le : ((S3_fix.drop (estar - 1)).map Prod.snd).sum ≤ base_lp := by have := hL13_sum (estar - 1); omega
        dsimp only [lp_fr] at hrr
        dsimp only [w0_star] at hlm
        clear * - hrem hlm hrr hL_le hL_max_b; omega
      · have hnil : S3_fix.drop (estar - 1) = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_drop, hS3_fix_len]; dsimp only [m, rem_out] at hlt; clear * - hlt; omega)
        simp [hnil]
    exact hdiag estar hv_star hL3_star
  · have hestar_gt : e1_lo < estar := by
      by_contra hle; have heq : estar = e1_lo := by dsimp only [e1_lo] at hle ⊢; clear * - hestar_lo hle; omega
      by_cases h1 : e1_lo = 1
      · dsimp only [w0_star, rem_out] at hw_eq; clear * - hw_eq hmf_star heq h1; omega
      · have hmq : e1_lo = M - q := by dsimp only [e1_lo] at h1 ⊢; clear * - h1; omega
        have hR1_0 : q - (e2 + (M - e2 - estar)) = 0 := by clear * - heq hmq he_bounds; omega
        have hw0_m : w0_star = m := by
          by_contra hne
          have hlt : w0_star < rem_out.length := lt_of_le_of_ne (prefixFitCnt_le_len _ _) hne
          have hdp := List.drop_eq_getElem_cons (l := rem_out) hlt
          have hs := congrArg (fun l => (l.map (2 + ·)).sum) hdp
          simp only [List.map_cons, List.sum_cons] at hs
          have hpos := hout_pos _ (List.mem_of_mem_drop (List.getElem_mem hlt))
          clear * - hpk_star hR1_0 hs hpos; omega
        have hle_m : estar - 1 ≤ m := by dsimp only [m, rem_out]; clear * - hestar_hi he_bounds hL_eq hm_L; omega
        dsimp only [w0_star, m, rem_out] at hw_eq hw0_m hle_m
        clear * - hw_eq hmf_star hw0_m hle_m; omega
    have hw_eq2 : w0_star = estar - 2 := by
      have hprev := hmf_prev hestar_gt
      have hstep := prefixFitCnt_succ_le rem_out (p - (estar + e2))
      have hR0_eq : p - (estar + e2) + 1 = p - (estar - 1 + e2) := by
        dsimp only [e1_lo] at hestar_gt; clear * - hestar_gt hestar_lo hestar_hi he_bounds; omega
      rw [hR0_eq] at hstep; dsimp only [w0_star, rem_out] at hw_eq hstep ⊢
      dsimp only [e1_lo] at hestar_gt
      clear * - hprev hstep hmf_star hw_eq hestar_gt he_bounds; omega
    have hw0_lt_m : estar - 2 < m := by
      dsimp only [e1_lo] at hestar_gt; dsimp only [m, rem_out]
      clear * - hestar_hi he_bounds hL_eq hm_L hestar_gt; omega
    have hw_lt2 : w0_star < rem_out.length := by change w0_star < m; rw [hw_eq2]; exact hw0_lt_m
    have hrem_st := prefixFitCnt_rem_lt rem_out (p - (estar + e2)) hw_lt2
    have hlm_st := hL_max_ge (rem_out[w0_star]'hw_lt2) (List.mem_of_mem_drop (List.getElem_mem _))
    have htk_eq2 : rem_out.take w0_star = rem_out.take (estar - 2) := congrArg rem_out.take hw_eq2
    have hdp_eq2 : rem_out.drop w0_star = rem_out.drop (estar - 2) := congrArg rem_out.drop hw_eq2
    rw [htk_eq2] at hc0_star hrem_st
    rw [hdp_eq2] at hpk_star
    have hrr_st := hrr_sum_of estar (estar - 2) hestar_lo hestar_hi hc0_star hpk_star
    have hL13_st := hL13_sum (estar - 1)
    by_cases hdir : ((S3_fix.take (estar - 1)).map Prod.snd).sum + 1 ≤
        p - (estar + e2) - ((rem_out.take (estar - 2)).map (2 + ·)).sum + rr2
    · let e3 := M - e2 - estar
      have hsp_out : ((rem_out.take (estar - 2) ++ rem_out.drop (estar - 2) ++ out_lps.take w2 : List ℕ) : Multiset ℕ) =
          (out_lps : Multiset ℕ) := by
        rw [List.take_append_drop]; simp only [rem_out, multiset_coe_append_eq]
        rw [add_comm, ← multiset_coe_append_eq, List.take_append_drop]
      have hms_tot : ((S3_fix.take (estar - 1) : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) +
          ((S3_fix.drop (estar - 1) : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) := by
        rw [← hS3_free_ms, htight.2.2.2.2]; simp only [Multiset.coe_nil, add_zero]
        rw [← multiset_coe_append_eq, List.take_append_drop]
      have he13_eq : estar + e3 = M - e2 := by clear * - hestar_lo hestar_hi he_bounds; omega
      have he_le_m : estar - 1 ≤ m := by dsimp only [m, rem_out]; clear * - hestar_hi he_bounds hL_eq hm_L; omega
      refine ⟨estar, e3, rem_out.take (estar - 2), rem_out.drop (estar - 2), out_lps.take w2,
        S3_fix.take (estar - 1), S3_fix.drop (estar - 1),
        by clear * - hestar_lo he_bounds; omega, by dsimp only [e3]; clear * - hestar_hi he_bounds; omega,
        by dsimp only [e3]; clear * - hestar_lo hestar_hi he_bounds; omega, hsp_out, hc0_star, hpk_star,
        by rw [he13_eq]; exact hout2_le,
        by clear * - hestar_hi he_bounds; omega, by dsimp only [e3]; clear * - hestar_lo he_bounds; omega,
        by rw [he13_eq]; clear * - he2_eq hM4 hM_lt hp2 hpq hqt; omega,
        by rw [List.length_take, hS3_fix_len]; dsimp only [m, rem_out] at he_le_m; exact min_eq_left he_le_m,
        by rw [List.length_drop, hS3_fix_len]; dsimp only [e3]; clear * - hL_eq hm_L hestar_lo hestar_hi he_bounds; omega,
        hms_tot, ?_⟩
      have hP1_a := hS3_fix_sum_a (estar - 1) he_le_m
      have hP3_a := hS3_drop_sum_a (estar - 1) he_le_m
      have hlen0 : (rem_out.take (estar - 2)).length = estar - 2 := by rw [List.length_take]; dsimp only [m] at hw0_lt_m; clear * - hw0_lt_m; omega
      have hlen1 : (rem_out.drop (estar - 2)).length = m - (estar - 2) := by simp [m]
      have hw2_len : (out_lps.take w2).length = w2 := by simp [hw2_le]
      have h2e : 2 ≤ estar := by dsimp only [e1_lo] at hestar_gt; clear * - hestar_gt he_bounds; omega
      have hc1_1 : c1 = 1 := htight.2.2.1
      have h3_lp : ((S3_fix.drop (estar - 1)).map Prod.snd).sum ≤
          q - (e2 + (M - e2 - estar)) - ((rem_out.drop (estar - 2)).map (2 + ·)).sum + rr2 := by
        dsimp only [lp_fr, w0_star] at hrr_st hlm_st
        clear * - hrr_st hrem_st hlm_st hL13_st hL_max_b; omega
      simp only [he13_eq, hP1_a, hP3_a, hlen0, hlen1, hw2_len]
      dsimp only [e3, m]
      dsimp only [rr2, rem_out] at hdir h3_lp ⊢
      refine ⟨by clear * - hdir; omega,
        by clear * - hdir h2e; omega,
        by clear * - hdir h2e hc1_1; omega,
        h3_lp,
        by clear * - h3_lp h2e; omega,
        by clear * - h3_lp h2e; omega,
        by clear * -; omega,
        Or.inr (by clear * - h2e; omega)⟩
    · have hR1_drop : q - (e2 + (M - e2 - (estar - 1))) + 1 = q - (e2 + (M - e2 - estar)) := by
        dsimp only [e1_lo] at hestar_gt; clear * - hestar_gt hestar_lo hestar_hi he_bounds; omega
      have hR0_inc : p - (estar + e2) ≤ p - (estar - 1 + e2) := by
        dsimp only [e1_lo] at hestar_gt; clear * - hestar_gt hestar_lo hestar_hi he_bounds; omega
      have hv_prev : S2bWlpValid p q M e2 rest_other.length rem_out (estar - 1) (estar - 2) := by
        dsimp only [e1_lo] at hestar_gt; dsimp only [m] at hw0_lt_m
        refine ⟨by clear * - hestar_gt; omega, by clear * - hestar_hi; omega, by clear * - hw0_lt_m; omega,
          by clear * - hestar_gt he_bounds; omega, by dsimp only [rem_out]; clear * - hm_L hestar_gt he_bounds; omega,
          by clear * - hc0_star hR0_inc; omega, ?_⟩
        dsimp only [lp_fr] at hrr_st; clear * - hdir hrr_st hL13_st hR1_drop hpk_star; omega
      have hL3_prev : ((S3_fix.drop (estar - 2)).map Prod.snd).sum ≤
          q - (e2 + (M - e2 - (estar - 1))) - ((rem_out.drop (estar - 2)).map (2 + ·)).sum + rr2 := by
        have hL_le : ((S3_fix.drop (estar - 2)).map Prod.snd).sum ≤ base_lp := by
          have := hL13_sum (estar - 2); omega
        dsimp only [lp_fr, w0_star] at hrr_st hlm_st
        clear * - hrr_st hrem_st hlm_st hR1_drop hL_le hL_max_b hc0_star hpk_star; omega
      exact hdiag (estar - 1) (by simpa [show estar - 1 - 1 = estar - 2 by dsimp only [e1_lo] at hestar_gt; clear * - hestar_gt he_bounds; omega] using hv_prev)
        (by simpa [show estar - 1 - 1 = estar - 2 by dsimp only [e1_lo] at hestar_gt; clear * - hestar_gt he_bounds; omega] using hL3_prev)

private lemma s2b_wlp_case1 {p q t U_unlp c1 M e2 w2 L_max eb_sh lp_fr S3_len estar : ℕ}
    {rest_other S3_fix free : List (ℕ × ℕ)} {out_lps : List ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hU : 1 ≤ U_unlp) (hc1 : 1 ≤ c1)
    (heb_le2 : eb_sh ≤ 2)
    (hout_pos : ∀ lp ∈ out_lps, 1 ≤ lp)
    (hM4 : 4 ≤ M) (hM_lt : M < p + q - 1) (he2_eq : e2 = max 1 (M - t))
    (hL_eq : rest_other.length = M - 2 - e2)
    (he_bounds : 1 ≤ max 1 (M - q) ∧ max 1 (M - q) ≤ min (p - e2) (M - e2 - 1) ∧
      min (p - e2) (M - e2 - 1) ≤ M - e2 - 1 ∧ min (p - e2) (M - e2 - 1) + e2 ≤ p)
    (hrest_23 : ∀ u ∈ rest_other, u.1 = 2 ∨ u.1 = 3)
    (hS3_len : S3_len = (rest_other.map (fun u => u.1 - 2)).sum)
    (hS_eq : (rest_other.map (fun u => u.1 - 2)).sum + eb_sh = out_lps.length + U_unlp + c1)
    (hR_tot : p + q + t = 2 * M + (out_lps.map (2 + ·)).sum + 2 * U_unlp + c1 +
      (lp_fr + (rest_other.map Prod.snd).sum))
    (hL_max_ge : ∀ lp ∈ out_lps, lp ≤ L_max) (hL_max_le : L_max ≤ lp_fr + 1)
    (hl_bounds : ∀ u ∈ rest_other, u.2 ≤ 2 * eb_sh + lp_fr ∧ 1 + u.2 ≤ 2 * eb_sh + lp_fr ∧
      u.2 ≤ eb_sh + lp_fr ∧ 2 * u.2 ≤ lp_fr + eb_sh)
    (hw2_le : w2 ≤ out_lps.length) (hm_eq : w2 + (out_lps.drop w2).length = out_lps.length)
    (hout2_le : ((out_lps.take w2).map (2 + ·)).sum ≤ t - (M - e2))
    (hpack_all : ∀ e1, max 1 (M - q) ≤ e1 → e1 ≤ min (p - e2) (M - e2 - 1) →
      (((out_lps.drop w2).drop (prefixFitCnt (out_lps.drop w2) (p - (e1 + e2)))).map (2 + ·)).sum ≤
        q - (e2 + (M - e2 - e1)))
    (hS3_fix_len : S3_fix.length = (out_lps.drop w2).length)
    (hfree_len : free.length = rest_other.length - (out_lps.drop w2).length)
    (hS3_free_ms : (S3_fix : Multiset (ℕ × ℕ)) + (free : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)))
    (hS3_fix_3 : ∀ u ∈ S3_fix, u.1 = 3)
    (hS3_fix_sum_a : ∀ k ≤ (out_lps.drop w2).length, ((S3_fix.take k).map (fun u => u.1 - 2)).sum = k)
    (hS3_drop_sum_a : ∀ k ≤ (out_lps.drop w2).length,
      ((S3_fix.drop k).map (fun u => u.1 - 2)).sum = (out_lps.drop w2).length - k)
    (hestar_hi : estar ≤ min (p - e2) (M - e2 - 1))
    (hval_star : S2bWlpValid p q M e2 rest_other.length (out_lps.drop w2) estar
      (prefixFitCnt (out_lps.drop w2) (p - (estar + e2))))
    (hEx_star : S2bWlpEx1 p c1 e2 w2 (t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum)
      (out_lps.drop w2) S3_fix free estar (prefixFitCnt (out_lps.drop w2) (p - (estar + e2)))) :
    S2bWlpGoal p q t c1 M e2 rest_other out_lps := by
  let rem_out := out_lps.drop w2
  let m := rem_out.length
  let rr2 := t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum
  let e1_hi := min (p - e2) (M - e2 - 1)
  let R0Valid (e : ℕ) : Prop := S2bWlpValid p q M e2 rest_other.length rem_out e (prefixFitCnt rem_out (p - (e + e2)))
  let R0Good (e : ℕ) : Prop := R0Valid e ∧ S2bWlpEx1 p c1 e2 w2 rr2 rem_out S3_fix free e (prefixFitCnt rem_out (p - (e + e2)))
  rcases nat_exists_max_in R0Good hestar_hi ⟨hval_star, hEx_star⟩ with
    ⟨e1, _he1_ge, _he1_hi, ⟨hval1, hEx1⟩, hmax1⟩
  let w0 := prefixFitCnt rem_out (p - (e1 + e2))
  have hmaxT := s2b_wlp_max_T hp2 hpq hqt hU hc1 heb_le2 hM4 hM_lt he2_eq he_bounds hrest_23 hS3_len hS_eq
    hR_tot hl_bounds hm_eq hout2_le hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval1 hEx1
  rcases hmaxT with ⟨T, Tc, hT_len, hT_ms, hG1, hG3_or_sw⟩
  rcases hG3_or_sw with hG3 | hsw
  · exact s2b_wlp_done hp2 hpq hqt hM4 hM_lt he2_eq hL_eq he_bounds hw2_le hout2_le
      hS3_fix_len hfree_len hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval1 hT_len hT_ms hG1 hG3
  · rcases s2b_wlp_sums hp2 hpq hqt hM4 hM_lt he2_eq he_bounds hS3_len hR_tot hout2_le
      hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval1 hT_ms with ⟨hrr_sum, hP_tot, hPlp_tot, hP1_ge, _hP3_ge⟩
    have hrr0_small_or_full : p - (e1 + e2) - ((rem_out.take w0).map (2 + ·)).sum ≤ L_max + 1 ∨ w0 = m := by
      by_cases hlt : w0 < m
      · left; have hrem := prefixFitCnt_rem_lt rem_out (p - (e1 + e2)) hlt
        have hle := hL_max_ge (rem_out[w0]'hlt) (List.mem_of_mem_drop (List.getElem_mem hlt))
        dsimp only [w0] at hle ⊢; omega
      · right; have := prefixFitCnt_le_len rem_out (p - (e1 + e2)); dsimp only [w0, m] at hlt ⊢; omega
    by_cases hlt_hi : e1 < e1_hi
    · let w0' := prefixFitCnt rem_out (p - (e1 + 1 + e2))
      have hR0_drop : p - (e1 + 1 + e2) + 1 = p - (e1 + e2) := by
        dsimp only [e1_hi] at hlt_hi; clear * - hlt_hi he_bounds; omega
      have hw0'_step : w0' = w0 ∨ w0' + 1 = w0 := by
        have h1 := prefixFitCnt_mono rem_out (c1 := p - (e1 + 1 + e2)) (c2 := p - (e1 + e2)) (by omega)
        have h2 := prefixFitCnt_succ_le rem_out (p - (e1 + 1 + e2))
        rw [hR0_drop] at h2; dsimp only [w0, w0']; omega
      by_cases hv1 : R0Valid (e1 + 1)
      · have hnf_ex : ¬ S2bWlpEx1 p c1 e2 w2 rr2 rem_out S3_fix free (e1 + 1) w0' := fun hex => hmax1 hlt_hi ⟨hv1, hex⟩
        rcases hw0'_step with hw_eq | hw_drop
        · exact s2b_wlp_step_e1_up hp2 hpq hqt hU hc1 heb_le2 hM4 hM_lt he2_eq hL_eq he_bounds
            hrest_23 hS3_len hS_eq hR_tot hl_bounds hw2_le hm_eq hout2_le
            hS3_fix_len hfree_len hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval1
            (by dsimp only [R0Valid] at hv1; change S2bWlpValid p q M e2 rest_other.length rem_out (e1 + 1) w0; rw [← hw_eq]; exact hv1)
            (by change ¬ S2bWlpEx1 p c1 e2 w2 rr2 rem_out S3_fix free (e1 + 1) w0; rw [← hw_eq]; exact hnf_ex)
            ⟨T, Tc, hT_len, hT_ms, hG1, Or.inr hsw⟩
        · have hTc_len2 : 2 ≤ Tc.length := by
            have hcard_T := congrArg Multiset.card hT_ms
            simp only [Multiset.card_add, Multiset.coe_card, hT_len, hfree_len] at hcard_T
            have hv1_w := hv1.2.2.2.2.1
            dsimp only [R0Valid, S2bWlpValid, w0, w0', rem_out] at hcard_T hval1 hv1_w hw_drop
            clear * - hcard_T hv1_w hw_drop hval1 hL_eq he_bounds; omega
          rcases List.exists_mem_of_ne_nil Tc (List.ne_nil_of_length_pos (by omega)) with ⟨v1, hv1_m⟩
          rcases list_extract_mem hv1_m with ⟨Tc1, hTc1_len, hTc_m1⟩
          rcases List.exists_mem_of_ne_nil Tc1 (List.ne_nil_of_length_pos (by omega)) with ⟨v2, hv2_m⟩
          rcases list_extract_mem hv2_m with ⟨Tc2, _, hTc_m2⟩
          have hms2 : ((v1 :: v2 :: T : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) +
              (Tc2 : Multiset (ℕ × ℕ)) = (free : Multiset (ℕ × ℕ)) := by
            rw [← hT_ms, hTc_m1, hTc_m2]; simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; abel
          have hnf : ¬ S2bWlpGood1 p c1 e2 w2 rr2 rem_out S3_fix (e1 + 1) w0' (v1 :: v2 :: T) := fun hg =>
            hnf_ex ⟨v1 :: v2 :: T, Tc2, by
              simp [hT_len]; dsimp only [R0Valid, S2bWlpValid] at hval1; clear * - hw_drop hval1 he_bounds; omega,
              hms2, hg⟩
          have hv1_in : v1 ∈ rest_other := Multiset.mem_coe.mp (by
            rw [← hS3_free_ms]; exact Multiset.mem_add.mpr (Or.inr (by rw [← hT_ms]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hv1_m)))))
          have hv2_in : v2 ∈ rest_other := Multiset.mem_coe.mp (by
            rw [← hS3_free_ms]; exact Multiset.mem_add.mpr (Or.inr (by
              rw [← hT_ms, hTc_m1]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_cons_of_mem (Multiset.mem_coe.mpr hv2_m))))))
          have hv1b := hl_bounds v1 hv1_in; have hv2b := hl_bounds v2 hv2_in
          have hv1_23 := hrest_23 v1 hv1_in; have hv2_23 := hrest_23 v2 hv2_in
          have hw0'_lt : w0' < m := by have := hval1.2.2.1; dsimp only [m]; clear * - this hw_drop; omega
          have hrr0_inc : p - (e1 + 1 + e2) - ((rem_out.take w0').map (2 + ·)).sum =
              p - (e1 + e2) - ((rem_out.take w0).map (2 + ·)).sum + 1 + rem_out[w0']'hw0'_lt := by
            have htk : rem_out.take w0 = rem_out.take w0' ++ [rem_out[w0']'hw0'_lt] := by
              rw [← hw_drop]; exact List.take_succ_eq_append_getElem hw0'_lt
            have hsum_tk := congrArg (fun l => (l.map (2 + ·)).sum) htk
            simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hsum_tk
            have hc0_v : ((rem_out.take w0).map (2 + ·)).sum ≤ p - (e1 + e2) := hval1.2.2.2.2.2.1
            clear * - hR0_drop hsum_tk hc0_v; omega
          have hlp_drop_pos : 1 ≤ rem_out[w0']'hw0'_lt := hout_pos _ (List.mem_of_mem_drop (List.getElem_mem hw0'_lt))
          have hS3_tk_sp : S3_fix.take w0 = S3_fix.take w0' ++ [S3_fix[w0']'(by rw [hS3_fix_len]; exact hw0'_lt)] := by
            rw [← hw_drop]; exact List.take_succ_eq_append_getElem (by rw [hS3_fix_len]; exact hw0'_lt)
          have hS3_tk_a := congrArg (fun l => (l.map (fun u => u.1 - 2)).sum) hS3_tk_sp
          have hS3_tk_l := congrArg (fun l => (l.map Prod.snd).sum) hS3_tk_sp
          have hS3_el3 : (S3_fix[w0']'(by rw [hS3_fix_len]; exact hw0'_lt)).1 = 3 := hS3_fix_3 _ (List.getElem_mem _)
          simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hS3_el3] at hS3_tk_a
          simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hS3_tk_l
          have hP3_ge_v12 : (out_lps.drop w2).length - w0 + (v1.1 - 2) + (v2.1 - 2) ≤
              ((S3_fix.drop w0 ++ Tc).map (fun x => x.1 - 2)).sum := by
            have hTc_m12 : (Tc : Multiset (ℕ × ℕ)) = v1 ::ₘ v2 ::ₘ (Tc2 : Multiset (ℕ × ℕ)) := by rw [hTc_m1, hTc_m2]
            have h1 := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map (fun x => x.1 - 2)).sum) hTc_m12
            simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_coe, Multiset.sum_coe] at h1
            rw [List.map_append, List.sum_append, hS3_drop_sum_a w0 hval1.2.2.1]; omega
          exact s2b_wlp_done hp2 hpq hqt hM4 hM_lt he2_eq hL_eq he_bounds hw2_le hout2_le
            hS3_fix_len hfree_len hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval1 hT_len hT_ms hG1 (by
              have hS_a : ((S3_fix.take w0 ++ T).map (fun x => x.1 - 2)).sum +
                  ((S3_fix.drop w0 ++ Tc).map (fun x => x.1 - 2)).sum + eb_sh =
                  w0 + ((out_lps.drop w2).length - w0) + w2 + U_unlp + c1 := by
                have hw0_m := hval1.2.2.1; dsimp only [w0, rem_out] at hw0_m hP_tot ⊢
                clear * - hS_eq hS3_len hP_tot hm_eq hw0_m; omega
              have hR_a := hPlp_tot ▸ hrr_sum
              have hP1'_eq : ((S3_fix.take w0' ++ v1 :: v2 :: T).map (fun x => x.1 - 2)).sum + 1 =
                  ((S3_fix.take w0 ++ T).map (fun x => x.1 - 2)).sum + (v1.1 - 2) + (v2.1 - 2) := by
                simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
                clear * - hS3_tk_a; omega
              have hP1_lp'_le : ((S3_fix.take w0' ++ v1 :: v2 :: T).map Prod.snd).sum ≤
                  ((S3_fix.take w0 ++ T).map Prod.snd).sum + v1.2 + v2.2 := by
                simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
                clear * - hS3_tk_l; omega
              dsimp only [S2bWlpGood1, S2bWlpGood3, rr2] at hnf ⊢
              rw [hrr0_inc] at hnf
              exact s2b_wlp_good3_of_fail_drop hU hc1 heb_le2 hlp_drop_pos hw_drop
                hS_a hR_a hP1_ge hP3_ge_v12 hP1'_eq hP1_lp'_le
                (by clear * - hv1_23; omega) (by clear * - hv2_23; omega) hv1b.2.2.2 hv2b.2.2.2 hnf)
      · have hTc_le1 : Tc.length = 0 ∨ (Tc.length = 1 ∧ w0' + 1 = w0) := by
          have hne_val : ¬ (m - w0' ≤ rest_other.length - e1) := by
            intro hok; apply hv1
            dsimp only [R0Valid, S2bWlpValid] at hval1 ⊢
            dsimp only [e1_hi] at hlt_hi
            have hpk := hpack_all (e1 + 1) (by clear * - hval1; omega) (by omega)
            exact ⟨by clear * - hval1; omega, by omega, prefixFitCnt_le_len _ _,
              by dsimp only [w0, w0'] at hw0'_step; clear * - hw0'_step hval1; omega,
              by dsimp only [m, w0'] at hok; clear * - hok; omega,
              prefixFitCnt_sum_le _ _, hpk⟩
          have hTc_c : Tc.length + ((e1 - 1) - w0) = rest_other.length - m := by
            have hcard_T := congrArg Multiset.card hT_ms
            simp only [Multiset.card_add, Multiset.coe_card, hT_len, hfree_len] at hcard_T
            dsimp only [m, w0, rem_out] at hcard_T ⊢; omega
          dsimp only [R0Valid, S2bWlpValid, m, w0, w0', rem_out] at hval1 hne_val hTc_c hw0'_step ⊢
          clear * - hne_val hTc_c hw0'_step hval1 hL_eq he_bounds; omega
        exact s2b_wlp_done hp2 hpq hqt hM4 hM_lt he2_eq hL_eq he_bounds hw2_le hout2_le
          hS3_fix_len hfree_len hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval1 hT_len hT_ms hG1 (by
            rcases hTc_le1 with hTc0 | ⟨hTc1, hw_drop⟩
            · have hTc_nil : Tc = [] := List.eq_nil_of_length_eq_zero hTc0
              rw [hTc_nil]; dsimp only [S2bWlpGood3]
              rcases hrr0_small_or_full with hsmall | hfull_m
              · have hP3_eq : ((S3_fix.drop w0 ++ []).map (fun u : ℕ × ℕ => u.1 - 2)).sum = m - w0 := by
                  rw [List.append_nil, hS3_drop_sum_a w0 hval1.2.2.1]
                have hP3_lp_le : ((S3_fix.drop w0 ++ []).map Prod.snd).sum ≤ (rest_other.map Prod.snd).sum := by
                  rw [hTc_nil] at hPlp_tot; dsimp only [w0]; omega
                dsimp only [m, w0, rem_out, rr2] at hrr_sum hsmall hP3_eq hP3_lp_le ⊢
                rw [hP3_eq]
                clear * - hU hc1 hL_max_le hrr_sum hsmall hP3_lp_le; omega
              · have hdrop_nil : S3_fix.drop (prefixFitCnt rem_out (p - (e1 + e2))) = [] :=
                  List.eq_nil_of_length_eq_zero (by rw [List.length_drop, hS3_fix_len]; dsimp only [m, w0, rem_out] at hfull_m ⊢; omega)
                rw [List.append_nil, hdrop_nil]; simp
            · have hrr0_0 : p - (e1 + e2) - ((rem_out.take w0).map (2 + ·)).sum = 0 := by
                have hw0'_lt : w0' < m := by have := hval1.2.2.1; dsimp only [m]; clear * - this hw_drop; omega
                have hrem := prefixFitCnt_rem_lt rem_out (p - (e1 + 1 + e2)) hw0'_lt
                have htk : rem_out.take w0 = rem_out.take w0' ++ [rem_out[w0']'hw0'_lt] := by
                  rw [← hw_drop]; exact List.take_succ_eq_append_getElem hw0'_lt
                have hsum_tk := congrArg (fun l => (l.map (2 + ·)).sum) htk
                simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hsum_tk
                have hc0_v : ((rem_out.take w0).map (2 + ·)).sum ≤ p - (e1 + e2) := hval1.2.2.2.2.2.1
                dsimp only [w0'] at hsum_tk
                clear * - hR0_drop hrem hsum_tk hc0_v; omega
              rcases List.length_eq_one_iff.mp hTc1 with ⟨v, hv_eq⟩
              rw [hv_eq]; dsimp only [S2bWlpGood3]
              have hv_in : v ∈ rest_other := Multiset.mem_coe.mp (by
                rw [← hS3_free_ms]; exact Multiset.mem_add.mpr (Or.inr (by rw [← hT_ms, hv_eq]; simp)))
              have hv23 := hrest_23 v hv_in
              have hP3_le : ((S3_fix.drop w0 ++ [v]).map (fun u => u.1 - 2)).sum ≤ (m - w0) + 1 := by
                rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
                  hS3_drop_sum_a w0 hval1.2.2.1]; dsimp only [m, rem_out]; clear * - hv23; omega
              have hP3_lp_le : ((S3_fix.drop w0 ++ [v]).map Prod.snd).sum ≤ (rest_other.map Prod.snd).sum := by
                rw [hv_eq] at hPlp_tot; dsimp only [w0]; omega
              dsimp only [m, w0, rem_out, rr2] at hrr_sum hrr0_0 hP3_le hP3_lp_le ⊢
              clear * - hU hc1 hP3_le hP3_lp_le hrr_sum hrr0_0; omega)
    · exact s2b_wlp_done hp2 hpq hqt hM4 hM_lt he2_eq hL_eq he_bounds hw2_le hout2_le
        hS3_fix_len hfree_len hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval1 hT_len hT_ms hG1 (by
          dsimp only [S2bWlpGood3]
          have he_end : e1 = M - e2 - 1 ∨ e1 = p - e2 := by
            dsimp only [e1_hi, R0Valid, S2bWlpValid] at hlt_hi hval1; clear * - hlt_hi hval1; omega
          rcases he_end with hfull | hR0_0
          · have hTc_nil : Tc = [] := by
              have hcard_T := congrArg Multiset.card hT_ms
              simp only [Multiset.card_add, Multiset.coe_card, hT_len, hfree_len, hL_eq] at hcard_T
              have h1 := hval1.2.2.2.2.1; rw [hL_eq] at h1
              dsimp only [R0Valid, S2bWlpValid, w0, rem_out] at hcard_T hval1 h1
              exact List.eq_nil_of_length_eq_zero (by clear * - hcard_T h1 hfull he_bounds hval1; omega)
            have hw0_m_eq : (out_lps.drop w2).length - w0 = 0 := by
              have h1 := hval1.2.2.2.2.1; rw [hL_eq] at h1
              dsimp only [R0Valid, S2bWlpValid, w0, rem_out] at h1 ⊢
              clear * - h1 hfull he_bounds; omega
            have hdrop_nil : S3_fix.drop (prefixFitCnt rem_out (p - (e1 + e2))) = [] :=
              List.eq_nil_of_length_eq_zero (by rw [List.length_drop, hS3_fix_len]; dsimp only [w0] at hw0_m_eq; omega)
            rw [hTc_nil, List.append_nil, hdrop_nil]; simp
          · have hR0_zero : p - (e1 + e2) = 0 := by clear * - hR0_0; omega
            have hw0_0 : w0 = 0 := by dsimp only [w0]; rw [hR0_zero]; cases rem_out <;> simp [prefixFitCnt]
            have hrr0_0 : p - (e1 + e2) - (((out_lps.drop w2).take w0).map (2 + ·)).sum = 0 := by rw [hR0_zero]; simp
            have hP3_le : ((S3_fix.drop w0 ++ Tc).map (fun x => x.1 - 2)).sum ≤ S3_len := by dsimp only [w0]; omega
            have hP3_lp_le : ((S3_fix.drop w0 ++ Tc).map Prod.snd).sum ≤ (rest_other.map Prod.snd).sum := by dsimp only [w0]; omega
            dsimp only [w0, rem_out, rr2] at hrr_sum hrr0_0 hP3_le hP3_lp_le hw0_0 ⊢
            clear * - hU hc1 hm_eq hS_eq hS3_len hrr_sum hrr0_0 hP3_le hP3_lp_le hw0_0; omega)

private lemma s2b_find_Wlp_pos {p q t U_unlp c1 M e2 : ℕ}
    {W0 W1 : ℕ × ℕ} {rest_other : List (ℕ × ℕ)} {out_lps : List ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hqt : q ≤ t) (hU : 1 ≤ U_unlp) (hc1 : 1 ≤ c1)
    (hW_pos : 1 ≤ out_lps.length) (hout_pos : ∀ lp ∈ out_lps, 1 ≤ lp)
    (hW0_3 : 3 ≤ W0.1) (hW0_4 : W0.1 ≤ 4) (hW1_3 : 3 ≤ W1.1) (hW1_4 : W1.1 ≤ 4)
    (hM_lt : M < p + q - 1) (he2_eq : e2 = max 1 (M - t))
    (hL_eq : rest_other.length = M - 2 - e2)
    (hrest_23 : ∀ u ∈ rest_other, u.1 = 2 ∨ u.1 = 3)
    (hout_bound : ∀ lp ∈ out_lps, lp ≤ W0.2 + 1 ∧ lp ≤ W1.2 + 1 ∧
      (2 ≤ lp → ∀ u ∈ rest_other, u.1 = 3 → 1 ≤ u.2))
    (h3_bound : ∀ u ∈ rest_other, u.1 = 3 → u.2 ≤ W0.2 ∧ u.2 ≤ W1.2)
    (h2_bound : ∀ u ∈ rest_other, u.1 = 2 →
      u.2 ≤ W0.2 + (if W0.1 = 4 then 1 else 0) ∧ u.2 ≤ W1.2 + (if W1.1 = 4 then 1 else 0))
    (hS_eq : (rest_other.map (fun u => u.1 - 2)).sum + ((W0.1 - 3) + (W1.1 - 3)) =
      out_lps.length + U_unlp + c1)
    (hs_base_pos : 1 ≤ (rest_other.map Prod.snd).sum)
    (hR_tot : p + q + t = 2 * M + (out_lps.map (2 + ·)).sum + 2 * U_unlp + c1 +
      ((W0.2 + W1.2) + (rest_other.map Prod.snd).sum)) :
    S2bWlpGoal p q t c1 M e2 rest_other out_lps := by
  let eb_sh := (W0.1 - 3) + (W1.1 - 3)
  have heb_le2 : eb_sh ≤ 2 := by dsimp only [eb_sh]; omega
  let lp_fr := W0.2 + W1.2
  let S3 := rest_other.filter (fun u => decide (u.1 = 3))
  let S2 := rest_other.filter (fun u => decide (u.1 = 2))
  have hS3_len : S3.length = (rest_other.map (fun u => u.1 - 2)).sum := by
    dsimp only [S3]; clear * - hrest_23
    induction rest_other with
    | nil => simp
    | cons a tl iht =>
      have ha := hrest_23 a (by simp)
      have htl := iht (fun u hu => hrest_23 u (List.mem_cons_of_mem _ hu))
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      rcases ha with h2 | h3
      · simp [h2]; omega
      · simp [h3]; omega
  have hS32_ms : (S3 : Multiset (ℕ × ℕ)) + (S2 : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) := by
    dsimp only [S3, S2]; clear * - hrest_23
    induction rest_other with
    | nil => simp
    | cons a tl iht =>
      have ha := hrest_23 a (by simp)
      have htl := iht (fun u hu => hrest_23 u (List.mem_cons_of_mem _ hu))
      simp only [List.filter_cons]
      rcases ha with h2 | h3
      · rw [if_neg (by simp [h2]), if_pos (by simp [h2])]
        simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; rw [← htl]; abel
      · rw [if_pos (by simp [h3]), if_neg (by simp [h3])]
        simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; rw [← htl]; abel
  have hS32_len : S3.length + S2.length = rest_other.length := by
    have := congrArg Multiset.card hS32_ms; simp at this; exact this
  have hS_oth_ge_W : out_lps.length ≤ S3.length := by clear * - hU hc1 hW0_3 hW0_4 hW1_3 hW1_4 hS_eq hS3_len; omega
  have hM4 : 4 ≤ M := by clear * - hW_pos hS_oth_ge_W hS32_len hL_eq he2_eq; omega
  let L_max := out_lps.foldr max 0
  have hL_max_ge : ∀ lp ∈ out_lps, lp ≤ L_max := by
    intro lp hlp; dsimp only [L_max]; clear * - hlp
    induction out_lps with
    | nil => simp at hlp
    | cons a tl iht =>
      rcases List.mem_cons.mp hlp with rfl | htl
      · simp
      · simp only [List.foldr_cons]; exact le_trans (iht htl) (le_max_right _ _)
  have hL_max_mem : L_max ∈ out_lps := by
    have hne : out_lps ≠ [] := List.ne_nil_of_length_pos hW_pos
    dsimp only [L_max]; clear * - hne
    induction out_lps with
    | nil => exact absurd rfl hne
    | cons a tl iht =>
      cases tl with
      | nil => simp
      | cons b tl' =>
        have hrec := iht (by simp)
        change max a ((b :: tl').foldr max 0) ∈ a :: b :: tl'
        by_cases hle : a ≤ (b :: tl').foldr max 0
        · rw [max_eq_right hle]; exact List.mem_cons_of_mem _ hrec
        · rw [max_eq_left (by omega)]; exact List.mem_cons_self
  have hL_max_1 : 1 ≤ L_max := hout_pos L_max hL_max_mem
  have hL_max_b := hout_bound L_max hL_max_mem
  have hslack : 2 * L_max + 2 ≤ 2 * U_unlp + c1 + (lp_fr + (rest_other.map Prod.snd).sum) := by
    by_cases h2 : 2 ≤ L_max
    · dsimp only [lp_fr]; clear * - hU hc1 hs_base_pos hL_max_b h2; omega
    · clear * - hU hc1 hs_base_pos h2; omega
  have hl_bounds : ∀ u ∈ rest_other, u.2 ≤ 2 * eb_sh + lp_fr ∧ 1 + u.2 ≤ 2 * eb_sh + lp_fr ∧
      u.2 ≤ eb_sh + lp_fr ∧ 2 * u.2 ≤ lp_fr + eb_sh := by
    intro u hu
    have h23 := hrest_23 u hu
    have hnot00 : ¬ (eb_sh = 0 ∧ lp_fr = 0) := by
      rintro ⟨h0, h1⟩
      have hall0 : ∀ x ∈ rest_other, x.2 = 0 := by
        intro x hx; rcases hrest_23 x hx with h2 | h3
        · have hb := h2_bound x hx h2; dsimp only [eb_sh, lp_fr] at h0 h1; split_ifs at hb <;> omega
        · have hb := h3_bound x hx h3; dsimp only [lp_fr] at h1; omega
      have hblp0 : (rest_other.map Prod.snd).sum = 0 := by
        clear * - hall0; induction rest_other with | nil => simp | cons a tl iht =>
          simp [hall0 a (by simp), iht (fun x hx => hall0 x (List.mem_cons_of_mem _ hx))]
      omega
    rcases h23 with h2 | h3
    · have hb := h2_bound u hu h2; dsimp only [eb_sh, lp_fr] at hnot00 ⊢; split_ifs at hb <;> omega
    · have hb := h3_bound u hu h3; dsimp only [eb_sh, lp_fr] at hnot00 ⊢; omega
  have h2eb_lp_ge2 : 2 ≤ 2 * eb_sh + lp_fr := by
    have hex_lp : ∃ u ∈ rest_other, 1 ≤ u.2 := by
      by_contra hall; push Not at hall
      have h0 : (rest_other.map Prod.snd).sum = 0 := by
        clear * - hall; induction rest_other with | nil => simp | cons a tl iht =>
          have ha := hall a (by simp); have htl := iht (fun x hx => hall x (List.mem_cons_of_mem _ hx)); simp; omega
      omega
    rcases hex_lp with ⟨u, hu, hu_pos⟩
    have := (hl_bounds u hu).2.1; omega
  let w2 := prefixFitCnt out_lps (t - (M - e2))
  let rem_out := out_lps.drop w2
  let m := rem_out.length
  let rr2 := t - (M - e2) - ((out_lps.take w2).map (2 + ·)).sum
  have hw2_le : w2 ≤ out_lps.length := prefixFitCnt_le_len out_lps (t - (M - e2))
  have hout2_le : ((out_lps.take w2).map (2 + ·)).sum ≤ t - (M - e2) := prefixFitCnt_sum_le out_lps (t - (M - e2))
  have hm_eq : w2 + m = out_lps.length := by simp [m, rem_out]; omega
  let e1_lo := max 1 (M - q)
  let e1_hi := min (p - e2) (M - e2 - 1)
  have he_bounds : 1 ≤ e1_lo ∧ e1_lo ≤ e1_hi ∧ e1_hi ≤ M - e2 - 1 ∧ e1_hi + e2 ≤ p := by
    clear * - hp2 hpq hqt hU hc1 hM4 hM_lt he2_eq hR_tot; omega
  have hpack_all : ∀ e1, e1_lo ≤ e1 → e1 ≤ e1_hi →
      ((rem_out.drop (prefixFitCnt rem_out (p - (e1 + e2)))).map (2 + ·)).sum ≤ q - (e2 + (M - e2 - e1)) := by
    intro e1 h1 h2
    have heb := s2b_e_bounds_arith he2_eq he_bounds h1 h2
    have hR012 : (p - (e1 + e2)) + (q - (e2 + (M - e2 - e1))) + (t - (M - e2)) =
        (out_lps.map (2 + ·)).sum + (2 * U_unlp + c1 + (lp_fr + (rest_other.map Prod.snd).sum)) := by
      have hsum3 := heb.2.2.2.2.2.2.2
      dsimp only [lp_fr]; clear * - hsum3 hR_tot; omega
    exact (s2b_3bin_pack hL_max_ge hR012 hslack).1
  let S3_fix := S3.take m
  let free := S3.drop m ++ S2
  have hS3_fix_len : S3_fix.length = m := by simp [S3_fix]; clear * - hm_eq hS_oth_ge_W; omega
  have hfree_len : free.length = rest_other.length - m := by simp [free]; clear * - hS32_len hm_eq hS_oth_ge_W; omega
  have hS3_free_ms : (S3_fix : Multiset (ℕ × ℕ)) + (free : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) := by
    rw [← hS32_ms]; simp only [S3_fix, free, multiset_coe_append_eq]
    have : (S3.take m : Multiset (ℕ × ℕ)) + (S3.drop m : Multiset (ℕ × ℕ)) = (S3 : Multiset (ℕ × ℕ)) := by
      rw [← multiset_coe_append_eq, List.take_append_drop]
    rw [← add_assoc, this]
  have hS3_fix_3 : ∀ u ∈ S3_fix, u.1 = 3 := fun u hu => by
    have := (List.mem_filter.mp (List.mem_of_mem_take hu)).2; simpa using this
  have hS3_fix_in : ∀ u ∈ S3_fix, u ∈ rest_other := fun u hu => (List.mem_filter.mp (List.mem_of_mem_take hu)).1
  have hsum_all3 : ∀ l : List (ℕ × ℕ), (∀ u ∈ l, u.1 = 3) → (l.map (fun u => u.1 - 2)).sum = l.length := by
    intro l hl; induction l with
    | nil => simp
    | cons a tl iht =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, hl a (by simp)]
      have := iht (fun u hu => hl u (List.mem_cons_of_mem _ hu)); omega
  have hS3_fix_sum_a : ∀ k ≤ m, ((S3_fix.take k).map (fun u => u.1 - 2)).sum = k := by
    intro k hk; rw [hsum_all3 _ (fun u hu => hS3_fix_3 u (List.mem_of_mem_take hu))]; simp [hS3_fix_len, hk]
  have hS3_drop_sum_a : ∀ k ≤ m, ((S3_fix.drop k).map (fun u => u.1 - 2)).sum = m - k := by
    intro k hk; rw [hsum_all3 _ (fun u hu => hS3_fix_3 u (List.mem_of_mem_drop hu))]; simp [hS3_fix_len]
  have hex_estar_hi : prefixFitCnt rem_out (p - (e1_hi + e2)) ≤ e1_hi - 1 := by
    by_cases hfull : e1_hi = M - e2 - 1
    · have h1 := prefixFitCnt_le_len rem_out (p - (e1_hi + e2))
      dsimp only [m, rem_out] at hm_eq h1 ⊢
      clear * - h1 hfull hL_eq hm_eq hS_oth_ge_W hS32_len; omega
    · have hp0 : p - (e1_hi + e2) = 0 := by dsimp only [e1_hi] at hfull ⊢; omega
      rw [hp0]; have h0 : prefixFitCnt rem_out 0 = 0 := by cases rem_out <;> simp [prefixFitCnt]
      omega
  rcases nat_exists_min_in (fun e => prefixFitCnt rem_out (p - (e + e2)) ≤ e - 1) he_bounds.2.1 hex_estar_hi with
    ⟨estar, hestar_lo, hestar_hi, hmf_star, hmf_prev⟩
  by_cases hm_eq_L : m = rest_other.length
  · exact s2b_wlp_m_eq_L hp2 hpq hqt hU hc1 hW0_3 hW0_4 hW1_3 hW1_4 hM4 hM_lt he2_eq hL_eq he_bounds
      hout_pos (fun lp hlp => ⟨(hout_bound lp hlp).1, (hout_bound lp hlp).2.1⟩) h3_bound
      hS3_len (by clear * - hS32_len; omega) hS_eq hR_tot hL_max_ge hL_max_1 ⟨hL_max_b.1, hL_max_b.2.1⟩
      hw2_le hm_eq hout2_le hS3_fix_len hfree_len hS3_free_ms hS3_fix_3 hS3_fix_in
      hS3_fix_sum_a hS3_drop_sum_a hestar_lo hestar_hi hmf_star hmf_prev (hpack_all estar hestar_lo hestar_hi) hm_eq_L
  · have hm_lt : m < rest_other.length := by clear * - hm_eq_L hm_eq hS_oth_ge_W hS32_len; omega
    let w0_star := prefixFitCnt rem_out (p - (estar + e2))
    have hval_star : S2bWlpValid p q M e2 rest_other.length rem_out estar w0_star := by
      have hpk := hpack_all estar hestar_lo hestar_hi
      have hw1_le : m - w0_star ≤ rest_other.length - (estar - 1) := by
        by_cases heq : estar = e1_lo
        · by_cases h1 : e1_lo = 1
          · clear * - heq h1 hm_lt; omega
          · have hmq : e1_lo = M - q := by dsimp only [e1_lo] at h1 ⊢; omega
            have hR1_0 : q - (e2 + (M - e2 - estar)) = 0 := by clear * - heq hmq he_bounds; omega
            have hw0_m : w0_star = m := by
              by_contra hne
              have hlt : w0_star < rem_out.length := lt_of_le_of_ne (prefixFitCnt_le_len _ _) hne
              have hdp := List.drop_eq_getElem_cons (l := rem_out) hlt
              have hs := congrArg (fun l => (l.map (2 + ·)).sum) hdp
              simp only [List.map_cons, List.sum_cons] at hs
              have hpos := hout_pos _ (List.mem_of_mem_drop (List.getElem_mem hlt))
              dsimp only [w0_star] at hs; clear * - hpk hR1_0 hs hpos; omega
            clear * - hw0_m; omega
        · have hprev := hmf_prev (by dsimp only [e1_lo] at heq ⊢; clear * - hestar_lo heq; omega)
          have hstep := prefixFitCnt_succ_le rem_out (p - (estar + e2))
          have hR0_eq : p - (estar + e2) + 1 = p - (estar - 1 + e2) := by
            dsimp only [e1_lo] at heq; clear * - heq hestar_lo hestar_hi he_bounds; omega
          rw [hR0_eq] at hstep; dsimp only [w0_star]
          clear * - hprev hstep hm_lt hmf_star hestar_lo he_bounds; omega
      exact ⟨hestar_lo, hestar_hi, prefixFitCnt_le_len _ _, hmf_star, hw1_le,
        prefixFitCnt_sum_le _ _, hpk⟩
    by_cases hEx_star : S2bWlpEx1 p c1 e2 w2 rr2 rem_out S3_fix free estar w0_star
    · exact s2b_wlp_case1 hp2 hpq hqt hU hc1 heb_le2 hout_pos hM4 hM_lt he2_eq hL_eq he_bounds
        hrest_23 hS3_len hS_eq hR_tot hL_max_ge
        (by clear * - hL_max_b; omega) hl_bounds hw2_le hm_eq hout2_le
        hpack_all hS3_fix_len hfree_len hS3_free_ms hS3_fix_3 hS3_fix_sum_a hS3_drop_sum_a
        hestar_hi hval_star hEx_star
    · -- Unified descent on `e1 + w0`:
      have hEx_of_rr1_small : ∀ (e1 w0 : ℕ), S2bWlpValid p q M e2 rest_other.length rem_out e1 w0 →
          q - (e2 + (M - e2 - e1)) - ((rem_out.drop w0).map (2 + ·)).sum ≤ L_max + 1 →
          ((e1 - 1) - w0 = 0 ∨ q - (e2 + (M - e2 - e1)) - ((rem_out.drop w0).map (2 + ·)).sum = 0) →
          S2bWlpEx1 p c1 e2 w2 rr2 rem_out S3_fix free e1 w0 := by
        intro e1 w0 hval hrr1_le hside
        let kp := (e1 - 1) - w0
        have hms_kp : (free.take kp : Multiset (ℕ × ℕ)) + (free.drop kp : Multiset (ℕ × ℕ)) = (free : Multiset (ℕ × ℕ)) := by
          rw [← multiset_coe_append_eq, List.take_append_drop]
        refine ⟨free.take kp, free.drop kp, by
          rw [List.length_take, hfree_len]
          dsimp only [S2bWlpValid, m, rem_out] at hval ⊢
          clear * - hval hL_eq he_bounds; omega, hms_kp, ?_⟩
        rcases s2b_wlp_sums hp2 hpq hqt hM4 hM_lt he2_eq he_bounds hS3_len hR_tot hout2_le
          hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval hms_kp with ⟨hrr_sum, hP_tot, hPlp_tot, _, hP3_ge⟩
        dsimp only [S2bWlpGood1, rr2, rem_out]
        by_cases hL2 : 2 ≤ L_max
        · rcases hside with hkp0 | hrr1_0
          · by_cases heb0 : eb_sh = 0
            · have hS3_gt : m < S3.length := by dsimp only [eb_sh] at heb0; clear * - hU hc1 hm_eq hS_eq hS3_len heb0; omega
              rcases List.exists_mem_of_ne_nil (S3.drop m) (List.ne_nil_of_length_pos (by simp; omega)) with ⟨u, hu⟩
              have hu_in : u ∈ rest_other := (List.mem_filter.mp (List.mem_of_mem_drop hu)).1
              have hu_3 : u.1 = 3 := by simpa using (List.mem_filter.mp (List.mem_of_mem_drop hu)).2
              have hu_free : u ∈ free.drop kp := by
                have hkp_z : kp = 0 := hkp0
                rw [hkp_z]; simp only [List.drop_zero, free, List.mem_append]; exact Or.inl hu
              have hp3l : 1 ≤ ((S3_fix.drop w0 ++ free.drop kp).map Prod.snd).sum :=
                le_trans (hL_max_b.2.2 hL2 u hu_in hu_3)
                  (List.le_sum_of_mem (List.mem_map.mpr ⟨u, List.mem_append.mpr (Or.inr hu_free), rfl⟩))
              dsimp only [eb_sh, lp_fr, m, rem_out] at hm_eq hrr_sum h2eb_lp_ge2 heb0 hrr1_le hP_tot hPlp_tot hP3_ge ⊢
              clear * - hU hc1 hm_eq hS_eq hS3_len hL_max_1 hL_max_b hL2 hrr_sum hrr1_le hP_tot hPlp_tot hP3_ge hp3l h2eb_lp_ge2 heb0; omega
            · dsimp only [eb_sh, lp_fr, m, rem_out] at hm_eq hrr_sum h2eb_lp_ge2 heb0 hrr1_le hP_tot hPlp_tot hP3_ge ⊢
              clear * - hU hc1 hm_eq hS_eq hS3_len hL_max_1 hL_max_b hL2 hrr_sum hrr1_le hP_tot hPlp_tot hP3_ge h2eb_lp_ge2 heb0; omega
          · dsimp only [eb_sh, lp_fr, m, rem_out] at hm_eq hrr_sum h2eb_lp_ge2 hrr1_le hrr1_0 hP_tot hPlp_tot hP3_ge ⊢
            clear * - hU hc1 hm_eq hS_eq hS3_len hL_max_1 hL_max_b hL2 hrr_sum hrr1_le hrr1_0 hP_tot hPlp_tot hP3_ge h2eb_lp_ge2; omega
        · dsimp only [eb_sh, lp_fr, m, rem_out] at hm_eq hrr_sum h2eb_lp_ge2 hrr1_le hP_tot hPlp_tot hP3_ge ⊢
          clear * - hU hc1 hm_eq hS_eq hS3_len hL_max_1 hL_max_b hL2 hrr_sum hrr1_le hP_tot hPlp_tot hP3_ge h2eb_lp_ge2; omega
      have hdescent : ∀ n e1 w0, e1 + w0 = n → S2bWlpValid p q M e2 rest_other.length rem_out e1 w0 →
          ¬ S2bWlpEx1 p c1 e2 w2 rr2 rem_out S3_fix free e1 w0 →
          S2bWlpGoal p q t c1 M e2 rest_other out_lps := by
        intro n; induction n with
        | zero => intro e1 w0 h0 hval _; have := hval.1; clear * - h0 this he_bounds; omega
        | succ n ih =>
          intro e1 w0 hsum hval hnf
          by_cases hw_dn : 1 ≤ w0 ∧ S2bWlpValid p q M e2 rest_other.length rem_out e1 (w0 - 1)
          · by_cases hEx_dn : S2bWlpEx1 p c1 e2 w2 rr2 rem_out S3_fix free e1 (w0 - 1)
            · exact s2b_wlp_step_w0_up hp2 hpq hqt hU hc1 hM4 hM_lt he2_eq hL_eq he_bounds hrest_23
                (fun lp hlp => ⟨(hout_bound lp hlp).1, (hout_bound lp hlp).2.1⟩) h3_bound hS3_len hS_eq
                hR_tot h2eb_lp_ge2 hw2_le hm_eq hout2_le hS3_fix_len hfree_len hS3_free_ms hS3_fix_3
                hS3_fix_in hS3_fix_sum_a hS3_drop_sum_a hw_dn.2 (by rwa [Nat.sub_add_cancel hw_dn.1])
                (by rwa [Nat.sub_add_cancel hw_dn.1])
                (s2b_wlp_max_T hp2 hpq hqt hU hc1 heb_le2 hM4 hM_lt he2_eq he_bounds hrest_23 hS3_len hS_eq
                  hR_tot hl_bounds hm_eq hout2_le hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hw_dn.2 hEx_dn)
            · exact ih e1 (w0 - 1) (by clear * - hsum hw_dn; omega) hw_dn.2 hEx_dn
          · have hval_e_dn : S2bWlpValid p q M e2 rest_other.length rem_out (e1 - 1) w0 := by
              rcases hval with ⟨hlo, hhi, hw0_m, hw0_k, hw1_k, hc0, hc1'⟩
              have hrr1_gt0 : 1 ≤ q - (e2 + (M - e2 - e1)) - ((rem_out.drop w0).map (2 + ·)).sum := by
                by_contra h0
                exact hnf (hEx_of_rr1_small e1 w0 ⟨hlo, hhi, hw0_m, hw0_k, hw1_k, hc0, hc1'⟩
                  (by clear * - h0; omega) (Or.inr (by clear * - h0; omega)))
              have he1_gt_lo : e1_lo < e1 := by
                by_contra hle; have heq : e1 = e1_lo := by dsimp only [e1_lo] at hle ⊢; clear * - hlo hle; omega
                by_cases h1 : e1_lo = 1
                · have hw00 : w0 = 0 := by clear * - hw0_k heq h1; omega
                  exact hnf ⟨[], free, by simp [heq, h1, hw00], by simp, by simp [S2bWlpGood1, hw00]⟩
                · have hmq : e1_lo = M - q := by dsimp only [e1_lo] at h1 ⊢; clear * - h1; omega
                  have hR1_0 : q - (e2 + (M - e2 - e1)) = 0 := by clear * - heq hmq he_bounds; omega
                  clear * - hR1_0 hrr1_gt0; omega
              have hw0_lt_k : w0 < e1 - 1 := by
                by_contra hle; have hwk : w0 = e1 - 1 := by clear * - hw0_k hle; omega
                by_cases hw00 : w0 = 0
                · exact hnf ⟨[], free, by simp [hwk], by simp, by simp [S2bWlpGood1, hw00]⟩
                · have hw_pos : 1 ≤ w0 := by clear * - hw00; omega
                  have hdrop_gt : ((rem_out.drop (w0 - 1)).map (2 + ·)).sum > q - (e2 + (M - e2 - e1)) := by
                    by_contra hle'
                    apply hw_dn; refine ⟨hw_pos, hlo, hhi, by clear * - hw0_m; omega, by clear * - hw0_k; omega,
                      by dsimp only [m] at hm_lt; clear * - hw1_k hm_lt hwk; omega, ?_, by clear * - hle'; omega⟩
                    have htk := List.take_succ_eq_append_getElem (l := rem_out) (i := w0 - 1) (by clear * - hw_pos hw0_m; omega)
                    rw [Nat.sub_add_cancel hw_pos] at htk
                    have hs := congrArg (fun l => (l.map (2 + ·)).sum) htk
                    simp only [List.map_append, List.sum_append] at hs; clear * - hs hc0; omega
                  have hdp := List.drop_eq_getElem_cons (l := rem_out) (i := w0 - 1) (by clear * - hw_pos hw0_m; omega)
                  rw [Nat.sub_add_cancel hw_pos] at hdp
                  have hs := congrArg (fun l => (l.map (2 + ·)).sum) hdp
                  simp only [List.map_cons, List.sum_cons] at hs
                  have hlm := hL_max_ge (rem_out[w0 - 1]'(by clear * - hw_pos hw0_m; omega)) (List.mem_of_mem_drop (List.getElem_mem _))
                  exact hnf (hEx_of_rr1_small e1 w0 ⟨hlo, hhi, hw0_m, hw0_k, hw1_k, hc0, hc1'⟩
                    (by clear * - hdrop_gt hs hlm; omega) (Or.inl (by clear * - hwk; omega)))
              dsimp only [e1_lo] at he1_gt_lo
              refine ⟨by clear * - he1_gt_lo; omega, by clear * - hhi; omega, hw0_m, by clear * - hw0_lt_k; omega,
                by clear * - hw1_k; omega, ?_, ?_⟩
              · have : p - (e1 + e2) ≤ p - (e1 - 1 + e2) := by clear * - hlo hhi he_bounds he1_gt_lo; omega
                clear * - hc0 this; omega
              · have : q - (e2 + (M - e2 - (e1 - 1))) + 1 = q - (e2 + (M - e2 - e1)) := by
                  clear * - hlo hhi he_bounds he1_gt_lo; omega
                clear * - hc1' hrr1_gt0 this; omega
            by_cases hEx_dn : S2bWlpEx1 p c1 e2 w2 rr2 rem_out S3_fix free (e1 - 1) w0
            · exact s2b_wlp_step_e1_up hp2 hpq hqt hU hc1 heb_le2 hM4 hM_lt he2_eq hL_eq he_bounds
                hrest_23 hS3_len hS_eq hR_tot hl_bounds hw2_le hm_eq hout2_le
                hS3_fix_len hfree_len hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval_e_dn
                (by rwa [Nat.sub_add_cancel (by have := hval.1; clear * - this he_bounds; omega)])
                (by rwa [Nat.sub_add_cancel (by have := hval.1; clear * - this he_bounds; omega)])
                (s2b_wlp_max_T hp2 hpq hqt hU hc1 heb_le2 hM4 hM_lt he2_eq he_bounds hrest_23 hS3_len hS_eq
                  hR_tot hl_bounds hm_eq hout2_le hS3_free_ms hS3_fix_sum_a hS3_drop_sum_a hval_e_dn hEx_dn)
            · exact ih (e1 - 1) w0 (by have := hval.1; clear * - hsum this he_bounds; omega) hval_e_dn hEx_dn
      exact hdescent (estar + w0_star) estar w0_star rfl hval_star hEx_star

private lemma h2r1_h1_s2B_finish {d p q t s c2 c1 M e2 U_unlp : ℕ} {b : Multiset ℕ}
    {W0 W1 : ℕ × ℕ} {rest_other : List (ℕ × ℕ)} {out_lps : List ℕ}
    (he2 : 1 ≤ e2) (hU : 1 ≤ U_unlp) (hc1 : 1 ≤ c1)
    (hdA : p + q + t + s = d) (hdC : 2 * c2 + c1 = d)
    (hW0_3 : 3 ≤ W0.1) (hW1_3 : 3 ≤ W1.1)
    (hrest_ge2 : ∀ u ∈ rest_other, 2 ≤ u.1)
    (hs_rest : W0.2 + W1.2 + ((rest_other.map Prod.snd).sum + out_lps.sum) = s)
    (hS_rest : (rest_other.map (fun u => u.1 - 2)).sum + ((W0.1 - 3) + (W1.1 - 3)) = out_lps.length + U_unlp + c1)
    (hR_tot : p + q + t = 2 * M + (out_lps.map (2 + ·)).sum + 2 * U_unlp + c1 +
      ((W0.2 + W1.2) + (rest_other.map Prod.snd).sum))
    (hb_of_split : ∀ (p1_items p3_items : List (ℕ × ℕ)) (out0 out1 out2 : List ℕ),
      (p1_items : Multiset (ℕ × ℕ)) + (p3_items : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) →
      ((out0 ++ out1 ++ out2 : List ℕ) : Multiset ℕ) = (out_lps : Multiset ℕ) →
      ({W0.1 + 2 * W0.2, W1.1 + 2 * W1.2} : Multiset ℕ) +
      (p1_items.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) +
      Multiset.replicate (e2 - 1) 2 +
      (p3_items.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) +
      ((out0 ++ out1 ++ out2).map (fun lp => 1 + 2 * lp) : Multiset ℕ) +
      Multiset.replicate U_unlp 1 = b)
    (e1 e3 : ℕ) (out0 out1 out2 : List ℕ) (p1_items p3_items : List (ℕ × ℕ))
    (he1 : 1 ≤ e1) (he3 : 1 ≤ e3) (he123 : e1 + e2 + e3 = M)
    (ho_ms : ((out0 ++ out1 ++ out2 : List ℕ) : Multiset ℕ) = (out_lps : Multiset ℕ))
    (ho0 : (out0.map (2 + ·)).sum ≤ p - (e1 + e2))
    (ho1 : (out1.map (2 + ·)).sum ≤ q - (e2 + e3))
    (ho2 : (out2.map (2 + ·)).sum ≤ t - (e1 + e3))
    (hep : e1 + e2 ≤ p) (heq : e2 + e3 ≤ q) (het : e1 + e3 ≤ t)
    (hp1_len : p1_items.length = e1 - 1) (hp3_len : p3_items.length = e3 - 1)
    (hp_ms : (p1_items : Multiset (ℕ × ℕ)) + (p3_items : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)))
    (hbox : let rr0 := p - (e1 + e2) - (out0.map (2 + ·)).sum
     let rr1 := q - (e2 + e3) - (out1.map (2 + ·)).sum
     let rr2 := t - (e1 + e3) - (out2.map (2 + ·)).sum
     let P1 := (p1_items.map (fun u => u.1 - 2)).sum
     let P1_lp := (p1_items.map Prod.snd).sum
     let P3 := (p3_items.map (fun u => u.1 - 2)).sum
     let P3_lp := (p3_items.map Prod.snd).sum
     P1_lp ≤ rr0 + rr2 ∧ P1 + P1_lp ≤ rr0 + rr2 + out0.length + out2.length ∧
     2 * P1 + P1_lp ≤ rr0 + rr2 + c1 + 2 * (out0.length + out2.length) ∧
     P3_lp ≤ rr1 + rr2 ∧ P3 + P3_lp ≤ rr1 + rr2 + out1.length + out2.length ∧
     2 * P3 + P3_lp ≤ rr1 + rr2 + c1 + 2 * (out1.length + out2.length) ∧
     P1 ≤ out0.length + out2.length + U_unlp + c1 ∧
     P3 ≤ out1.length + out2.length + U_unlp + c1 ∧
     (1 ≤ (W0.2 + W1.2) + (rest_other.map Prod.snd).sum ∨ 2 ≤ c1 ∨
      ¬ (rr0 % 2 = 1 ∧ rr1 % 2 = 1 ∧ rr2 % 2 = 1))) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧
      fullCycleType z = Multiset.replicate c2 2 + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hw_tot : out0.length + out1.length + out2.length = out_lps.length := by
    have := congrArg Multiset.card ho_ms; simp at this; clear * - this; omega
  have ho_sum : out0.sum + out1.sum + out2.sum = out_lps.sum := by
    have := congrArg Multiset.sum ho_ms; simp at this; clear * - this; omega
  have ho_cost_sum : (out0.map (2 + ·)).sum + (out1.map (2 + ·)).sum + (out2.map (2 + ·)).sum =
      (out_lps.map (2 + ·)).sum := by
    have := congrArg (fun ms : Multiset ℕ => (ms.map (2 + ·)).sum) ho_ms; simp at this; clear * - this; omega
  have hcost_l : ∀ l : List ℕ, (l.map (2 + ·)).sum = 2 * l.length + l.sum := by
    clear * -; intro l; induction l with | nil => simp | cons a tl iht =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have hP_sum : (p1_items.map (fun u => u.1 - 2)).sum + (p3_items.map (fun u => u.1 - 2)).sum =
      (rest_other.map (fun u => u.1 - 2)).sum := by
    have := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map (fun u => u.1 - 2)).sum) hp_ms
    simp at this; exact this
  have hPlp_sum : (p1_items.map Prod.snd).sum + (p3_items.map Prod.snd).sum =
      (rest_other.map Prod.snd).sum := by
    have := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map Prod.snd).sum) hp_ms
    simp at this; exact this
  have hrr_tot : (p - (e1 + e2) - (out0.map (2 + ·)).sum) +
      (q - (e2 + e3) - (out1.map (2 + ·)).sum) +
      (t - (e1 + e3) - (out2.map (2 + ·)).sum) =
      2 * U_unlp + c1 + (W0.2 + W1.2) + (rest_other.map Prod.snd).sum := by
    clear * - he123 hep heq het ho0 ho1 ho2 ho_cost_sum hR_tot; omega
  rcases s2b_box_to_params hU hc1 hw_tot hS_rest hP_sum hPlp_sum hrr_tot
    hbox.1 hbox.2.1 hbox.2.2.1 hbox.2.2.2.1 hbox.2.2.2.2.1 hbox.2.2.2.2.2.1
    hbox.2.2.2.2.2.2.1 hbox.2.2.2.2.2.2.2.1 hbox.2.2.2.2.2.2.2.2 with
    ⟨mr0, mr1, mr2, u0, u1, u2, d0, d1, d2, hu_tot, h2u0, h2u1, h2u2, hmr_tot,
     hmd0, hmd1, hmd2, heb_s, heb_h1, heb_h3, hlp_s, hlp_h1, hlp_h3⟩
  have hp1_ge2 : ∀ u ∈ p1_items, 2 ≤ u.1 := fun u hu => by
    have hm : u ∈ (rest_other : Multiset (ℕ × ℕ)) := by rw [← hp_ms]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hu))
    exact hrest_ge2 u (Multiset.mem_coe.mp hm)
  have hp3_ge2 : ∀ u ∈ p3_items, 2 ≤ u.1 := fun u hu => by
    have hm : u ∈ (rest_other : Multiset (ℕ × ℕ)) := by rw [← hp_ms]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr hu))
    exact hrest_ge2 u (Multiset.mem_coe.mp hm)
  have hs_tot : out0.sum + out1.sum + out2.sum + (d0 + d1 + d2) = s := by
    clear * - ho_sum hs_rest hlp_s hPlp_sum; omega
  exact thetaWW_realize_2B2 he1 he2 he3 hc1 hdA hdC W0 W1 hW0_3 hW1_3
    p1_items p3_items out0 out1 out2 hp1_len hp3_len hp1_ge2 hp3_ge2
    mr0 mr1 mr2 u0 u1 u2 d0 d1 d2 hu_tot h2u0 h2u1 h2u2 hmr_tot
    (by rw [← hcost_l out0]; clear * - hmd0 hep ho0; omega)
    (by rw [← hcost_l out1]; clear * - hmd1 heq ho1; omega)
    (by rw [← hcost_l out2]; clear * - hmd2 het ho2; omega)
    hs_tot (by clear * - heb_s hP_sum; omega) (by clear * - heb_h1; omega) (by clear * - heb_h3; omega)
    (by clear * - hlp_s; omega) hlp_h1 hlp_h3
    (hb_of_split p1_items p3_items out0 out1 out2 hp_ms ho_ms)

private lemma h2r1_h1_s2B {d p q t s c2 c1 : ℕ} {b : Multiset ℕ}
    (hp2 : 2 ≤ p) (hpq : p ≤ q) (hq3 : 3 ≤ q) (hqt : q ≤ t) (hs1 : 1 ≤ s) (hc1 : 1 ≤ c1)
    (hdA : p + q + t + s = d) (hdC : 2 * c2 + c1 = d)
    (hb : Branch d b) (h1b : 1 ∈ b) (_hrb3 : 3 ≤ (b.filter (2 ≤ ·)).card)
    (h2ge3 : 2 ≤ (b.filter (3 ≤ ·)).card)
    (heuler : (s + 3) + b.card + (c2 + c1) = d + 2) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = p ::ₘ q ::ₘ t ::ₘ Multiset.replicate s 1 ∧
      fullCycleType y = b ∧
      fullCycleType z = Multiset.replicate c2 2 + Multiset.replicate c1 1 ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcard : 2 * s + 2 * b.card + c1 + 2 = d := by omega
  rcases peel_s2b hb.1 h1b hb.2.1 hcard hs1 hc1 h2ge3 with
    ⟨W0, W1, rem, hW0_3, hW1_3, hrem_pos, hsum_lp, hms_b, h10_pos, hzero_out, hdom_all, hout_all⟩
  let rem_ge3 := rem.filter (fun u => decide (3 ≤ u.1))
  let rem_eq2 := rem.filter (fun u => decide (u.1 = 2))
  let rem_ge2 := rem_ge3 ++ rem_eq2
  let rem_1lp := rem.filter (fun u => decide (u.1 = 1 ∧ 1 ≤ u.2))
  let rem_10 := rem.filter (fun u => decide (u.1 = 1 ∧ u.2 = 0))
  let rem_1 := rem_1lp ++ rem_10
  have hrem_split : ((rem_ge2 ++ rem_1 : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) = (rem : Multiset (ℕ × ℕ)) := by
    dsimp only [rem_ge2, rem_ge3, rem_eq2, rem_1, rem_1lp, rem_10]
    clear * - hrem_pos
    induction rem with
    | nil => simp
    | cons a tl iht =>
      have ha := hrem_pos a (by simp)
      have htl := iht (fun u hu => hrem_pos u (List.mem_cons_of_mem _ hu))
      simp only [List.filter_cons, multiset_coe_append_eq] at htl ⊢
      by_cases h3 : 3 ≤ a.1
      · rw [if_pos (by simp [h3]), if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega)]
        simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; rw [← htl]; abel
      · by_cases h2 : a.1 = 2
        · rw [if_neg (by simp [h3]), if_pos (by simp [h2]), if_neg (by simp; omega), if_neg (by simp; omega)]
          simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; rw [← htl]; abel
        · have h1 : a.1 = 1 := by omega
          by_cases hlp : 1 ≤ a.2
          · rw [if_neg (by simp [h3]), if_neg (by simp [h2]), if_pos (by simp [h1, hlp]), if_neg (by simp; omega)]
            simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; rw [← htl]; abel
          · have h0 : a.2 = 0 := by omega
            rw [if_neg (by simp [h3]), if_neg (by simp [h2]), if_neg (by simp; omega), if_pos (by simp [h1, h0])]
            simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; rw [← htl]; abel
  have hge2_prop : ∀ u ∈ rem_ge2, 2 ≤ u.1 ∧ u ∈ rem := fun u hu => by
    simp only [rem_ge2, rem_ge3, rem_eq2, List.mem_append, List.mem_filter, decide_eq_true_eq] at hu
    rcases hu with ⟨hm, h3⟩ | ⟨hm, h2⟩ <;> exact ⟨by omega, hm⟩
  have h1_prop : ∀ u ∈ rem_1, u.1 = 1 ∧ u ∈ rem := fun u hu => by
    simp only [rem_1, rem_1lp, rem_10, List.mem_append, List.mem_filter, decide_eq_true_eq] at hu
    rcases hu with ⟨hm, h1, _⟩ | ⟨hm, h1, _⟩ <;> exact ⟨h1, hm⟩
  have hlp_tot' : W0.2 + W1.2 + ((rem_ge2 ++ rem_1).map Prod.snd).sum = s := by
    have h1 := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map Prod.snd).sum) hrem_split
    simp only [Multiset.map_coe, Multiset.sum_coe] at h1; rw [h1]; exact hsum_lp
  have hb_eq' : ({W0.1 + 2 * W0.2, W1.1 + 2 * W1.2} : Multiset ℕ) +
      ((rem_ge2 ++ rem_1).map (fun u => u.1 + 2 * u.2) : Multiset ℕ) = b := by
    have h1 := congrArg (fun ms : Multiset (ℕ × ℕ) => ms.map (fun u => u.1 + 2 * u.2)) hrem_split
    simp only [Multiset.map_coe] at h1; rw [h1]; exact hms_b
  by_cases h2B1 : p + q - 1 ≤ rem_ge2.length + 3
  · -- Subcase 2B.1: `M = p + q - 1` single-face `Theta_WW`!
    have hge3_ord : ∀ u ∈ rem_ge2.drop (p + q - 4), 3 ≤ u.1 → ∀ v ∈ rem_ge2.take (p + q - 4), 3 ≤ v.1 := by
      intro u hu hu3 v hv
      have hlt : p + q - 4 < rem_ge3.length := by
        by_contra hge
        have hsub : rem_ge2.drop (p + q - 4) = rem_eq2.drop (p + q - 4 - rem_ge3.length) := by
          dsimp only [rem_ge2]; rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
        rw [hsub] at hu
        have h2 := (List.mem_filter.mp (List.mem_of_mem_drop hu)).2
        simp at h2; omega
      have htk : rem_ge2.take (p + q - 4) = rem_ge3.take (p + q - 4) := by
        simp [rem_ge2, List.take_append_of_le_length (by omega : p + q - 4 ≤ rem_ge3.length)]
      rw [htk] at hv
      have h3 := (List.mem_filter.mp (List.mem_of_mem_take hv)).2
      simpa using h3
    exact thetaWW_realize_2B1 hp2 hq3 hqt hs1 hc1 hdA hdC hcard hb.2.1 W0 W1 rem_ge2 rem_1
      hW0_3 hW1_3 (fun u hu => (hge2_prop u hu).1) (fun u hu => (h1_prop u hu).1)
      h2B1 hge3_ord hlp_tot' hb_eq'
  · -- Subcase 2B.2: `M = rem_ge2.length + 3 < p + q - 1`!
    let M := rem_ge2.length + 3
    have hM_lt : M < p + q - 1 := by omega
    let out_lps := rem_1lp.map Prod.snd
    let W_lp := out_lps.length
    let U_unlp := rem_10.length
    have hU : 1 ≤ U_unlp := h10_pos
    have hW_eq : W_lp = rem_1lp.length := by simp [W_lp, out_lps]
    have hb_card_eq : b.card = 2 + rem_ge2.length + W_lp + U_unlp := by
      have h1 := congrArg Multiset.card hb_eq'
      simp only [Multiset.insert_eq_cons, Multiset.card_add, Multiset.card_cons, Multiset.card_singleton,
        Multiset.coe_card, List.length_map, List.length_append, rem_1] at h1; omega
    have hsum_pair : ∀ l : List (ℕ × ℕ), (l.map (fun u => u.1 + 2 * u.2)).sum =
        (l.map Prod.fst).sum + 2 * (l.map Prod.snd).sum := by
      intro l; induction l with | nil => simp | cons a tl iht =>
        simp only [List.map_cons, List.sum_cons]; omega
    have hrem1_fst : (rem_1.map Prod.fst).sum = W_lp + U_unlp := by
      have h1 : ∀ l : List (ℕ × ℕ), (∀ u ∈ l, u.1 = 1) → (l.map Prod.fst).sum = l.length := by
        intro l hl; induction l with | nil => simp | cons a tl iht =>
          simp [hl a (by simp), iht (fun x hx => hl x (List.mem_cons_of_mem _ hx))]; omega
      rw [h1 rem_1 (fun u hu => (h1_prop u hu).1)]; simp [rem_1, hW_eq, U_unlp]
    have hrem1_snd : (rem_1.map Prod.snd).sum = out_lps.sum := by
      have h10_0 : (rem_10.map Prod.snd).sum = 0 := by
        have haux : ∀ l : List (ℕ × ℕ), (∀ u ∈ l, u.2 = 0) → (l.map Prod.snd).sum = 0 := by
          intro l hz; induction l with | nil => simp | cons a tl iht =>
            simp [hz a (by simp), iht (fun x hx => hz x (List.mem_cons_of_mem _ hx))]
        exact haux rem_10 (fun u hu => by have := (List.mem_filter.mp hu).2; simp at this; exact this.2)
      simp only [rem_1, List.map_append, List.sum_append, h10_0, add_zero, out_lps]
    have hge2_sub2 : (rem_ge2.map (fun u => u.1 - 2)).sum + 2 * rem_ge2.length = (rem_ge2.map Prod.fst).sum := by
      have haux : ∀ l : List (ℕ × ℕ), (∀ u ∈ l, 2 ≤ u.1) →
          (l.map (fun u => u.1 - 2)).sum + 2 * l.length = (l.map Prod.fst).sum := by
        intro l hge; induction l with | nil => simp | cons a tl iht =>
          have ha := hge a (by simp)
          have htl := iht (fun x hx => hge x (List.mem_cons_of_mem _ hx))
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      exact haux rem_ge2 (fun u hu => (hge2_prop u hu).1)
    have hS_ge2 : (rem_ge2.map (fun u => u.1 - 2)).sum + ((W0.1 - 3) + (W1.1 - 3)) = W_lp + U_unlp + c1 := by
      have h1 := congrArg Multiset.sum hb_eq'
      simp only [Multiset.insert_eq_cons, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton,
        Multiset.sum_coe, hsum_pair, List.map_append, List.sum_append, hrem1_fst, hb.2.1] at h1
      simp only [List.map_append, List.sum_append] at hlp_tot'
      clear * - hW0_3 hW1_3 hcard hb_card_eq h1 hlp_tot' hge2_sub2; omega
    have hout_cost : (out_lps.map (2 + ·)).sum = 2 * W_lp + out_lps.sum := by
      have haux : ∀ l : List ℕ, (l.map (2 + ·)).sum = 2 * l.length + l.sum := by
        intro l; induction l with | nil => simp | cons a tl iht =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
      exact haux out_lps
    have hR_tot_ge2 : p + q + t = 2 * M + (out_lps.map (2 + ·)).sum + 2 * U_unlp + c1 +
        ((W0.2 + W1.2) + (rem_ge2.map Prod.snd).sum) := by
      simp only [List.map_append, List.sum_append, hrem1_snd] at hlp_tot'
      dsimp only [M]; clear * - hdA hcard hb_card_eq hlp_tot' hout_cost; omega
    -- Extract `e2 - 1` untouched `(2, 0)` elements from `rem_ge2` to form `rest_other` of length `M - 2 - e2`!
    let e2 := max 1 (M - t)
    have he2_eq : e2 = max 1 (M - t) := rfl
    let rem_20 := rem_ge2.filter (fun u => decide (u.1 = 2 ∧ u.2 = 0))
    let rem_non20 := rem_ge2.filter (fun u => !decide (u.1 = 2 ∧ u.2 = 0))
    have h20_ms : (rem_non20 : Multiset (ℕ × ℕ)) + (rem_20 : Multiset (ℕ × ℕ)) = (rem_ge2 : Multiset (ℕ × ℕ)) := by
      have haux : ∀ l : List (ℕ × ℕ),
          ((l.filter (fun u => !decide (u.1 = 2 ∧ u.2 = 0)) : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) +
          ((l.filter (fun u => decide (u.1 = 2 ∧ u.2 = 0)) : List (ℕ × ℕ)) : Multiset (ℕ × ℕ)) =
          (l : Multiset (ℕ × ℕ)) := by
        intro l; induction l with | nil => simp | cons a tl iht =>
          simp only [List.filter_cons]
          by_cases h : a.1 = 2 ∧ a.2 = 0
          · rw [if_neg (by simp [h]), if_pos (by simp [h])]
            simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; rw [← iht]; abel
          · rw [if_pos (by simp [h]), if_neg (by simp [h])]
            simp only [multiset_coe_cons_eq, ← Multiset.singleton_add]; rw [← iht]; abel
      exact haux rem_ge2
    have h20_len : rem_non20.length + rem_20.length = rem_ge2.length := by
      have := congrArg Multiset.card h20_ms; simp at this; exact this
    have hnon20_le : rem_non20.length ≤ (rem_ge2.map (fun u => u.1 - 2)).sum + (rem_ge2.map Prod.snd).sum := by
      have haux : ∀ l : List (ℕ × ℕ), (∀ u ∈ l, 2 ≤ u.1) →
          (l.filter (fun u => !decide (u.1 = 2 ∧ u.2 = 0))).length ≤
          (l.map (fun u => u.1 - 2)).sum + (l.map Prod.snd).sum := by
        intro l hge; induction l with
        | nil => simp
        | cons a tl iht =>
          have ha := hge a (by simp)
          have htl := iht (fun x hx => hge x (List.mem_cons_of_mem _ hx))
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases h : a.1 = 2 ∧ a.2 = 0
          · rw [if_neg (by simp [h])]; omega
          · rw [if_pos (by simp [h])]; simp only [List.length_cons]; omega
      exact haux rem_ge2 (fun u hu => (hge2_prop u hu).1)
    have he2_le_20 : e2 - 1 ≤ rem_20.length := by
      by_cases he2_1 : e2 = 1
      · omega
      · have he2_mt : e2 = M - t := by dsimp only [e2] at he2_1 ⊢; omega
        have hout_ge3 : 3 * W_lp ≤ (out_lps.map (2 + ·)).sum := by
          have hp_out : ∀ lp ∈ out_lps, 1 ≤ lp := fun lp hlp => by
            rcases List.mem_map.mp hlp with ⟨u, hu, rfl⟩
            have := (List.mem_filter.mp hu).2; simp at this; exact this.2
          have haux : ∀ l : List ℕ, (∀ lp ∈ l, 1 ≤ lp) → 3 * l.length ≤ (l.map (2 + ·)).sum := by
            intro l hp; induction l with | nil => simp | cons a tl iht =>
              have ha := hp a (by simp)
              have htl := iht (fun x hx => hp x (List.mem_cons_of_mem _ hx))
              simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
          exact haux out_lps hp_out
        have h3t : p + q + t ≤ 3 * t := by omega
        dsimp only [M] at he2_mt hR_tot_ge2 ⊢
        clear * - he2_1 he2_mt h3t hR_tot_ge2 hout_ge3 hS_ge2 h20_len hnon20_le hU hc1; omega
    let rest_other := rem_non20 ++ rem_20.drop (e2 - 1)
    have hrest_ms : (rest_other : Multiset (ℕ × ℕ)) + Multiset.replicate (e2 - 1) (2, 0) = (rem_ge2 : Multiset (ℕ × ℕ)) := by
      have htk_rep : (rem_20.take (e2 - 1) : Multiset (ℕ × ℕ)) = Multiset.replicate (e2 - 1) (2, 0) := by
        have hall : ∀ u ∈ rem_20.take (e2 - 1), u = (2, 0) := fun u hu => by
          have := (List.mem_filter.mp (List.mem_of_mem_take hu)).2; simp at this; exact Prod.ext this.1 this.2
        have hlen : (rem_20.take (e2 - 1)).length = e2 - 1 := by simp [he2_le_20]
        have haux : ∀ l : List (ℕ × ℕ), (∀ u ∈ l, u = (2, 0)) → (l : Multiset (ℕ × ℕ)) = Multiset.replicate l.length (2, 0) := by
          intro l h; induction l with | nil => simp | cons a tl iht =>
            rw [h a (by simp), multiset_coe_cons_eq, List.length_cons, Multiset.replicate_succ,
              iht (fun x hx => h x (List.mem_cons_of_mem _ hx))]
        exact (haux _ hall).trans (by rw [hlen])
      rw [← htk_rep, ← h20_ms]; simp only [rest_other, multiset_coe_append_eq]
      have hsp : (rem_20.take (e2 - 1) : Multiset (ℕ × ℕ)) + (rem_20.drop (e2 - 1) : Multiset (ℕ × ℕ)) =
          (rem_20 : Multiset (ℕ × ℕ)) := by rw [← multiset_coe_append_eq, List.take_append_drop]
      rw [← hsp]; abel
    have hrest_len : rest_other.length = M - 2 - e2 := by
      have := congrArg Multiset.card hrest_ms; simp only [Multiset.card_add, Multiset.coe_card, Multiset.card_replicate] at this
      dsimp only [M]; clear * - this he2_le_20 h20_len; omega
    have hrest_in_ge2 : ∀ u ∈ rest_other, u ∈ rem_ge2 := fun u hu => by
      have : u ∈ (rem_ge2 : Multiset (ℕ × ℕ)) := by rw [← hrest_ms]; exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr hu))
      exact Multiset.mem_coe.mp this
    have hrest_sub2 : (rest_other.map (fun u => u.1 - 2)).sum = (rem_ge2.map (fun u => u.1 - 2)).sum := by
      have := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map (fun u => u.1 - 2)).sum) hrest_ms
      simp at this; exact this
    have hrest_snd : (rest_other.map Prod.snd).sum = (rem_ge2.map Prod.snd).sum := by
      have := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map Prod.snd).sum) hrest_ms
      simp at this; exact this
    have hS_rest : (rest_other.map (fun u => u.1 - 2)).sum + ((W0.1 - 3) + (W1.1 - 3)) = W_lp + U_unlp + c1 := by
      rw [hrest_sub2]; exact hS_ge2
    have hR_tot : p + q + t = 2 * M + (out_lps.map (2 + ·)).sum + 2 * U_unlp + c1 +
        ((W0.2 + W1.2) + (rest_other.map Prod.snd).sum) := by
      rw [hrest_snd]; exact hR_tot_ge2
    have hrem1_ms_b : (rem_1.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) =
        (out_lps.map (fun lp => 1 + 2 * lp) : Multiset ℕ) + Multiset.replicate U_unlp 1 := by
      have h1lp : rem_1lp.map (fun u => u.1 + 2 * u.2) = out_lps.map (fun lp => 1 + 2 * lp) := by
        dsimp only [out_lps]; rw [List.map_map]; apply List.map_congr_left
        intro u hu; have := (List.mem_filter.mp hu).2; simp at this; simp [this.1]
      have h10 : (rem_10.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) = Multiset.replicate U_unlp 1 := by
        have haux : ∀ l : List (ℕ × ℕ), (∀ u ∈ l, u.1 + 2 * u.2 = 1) →
            (l.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) = Multiset.replicate l.length 1 := by
          intro l hall; induction l with | nil => simp | cons a tl iht =>
            rw [List.map_cons, hall a (by simp), multiset_coe_cons_eq, List.length_cons,
              Multiset.replicate_succ, iht (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
        exact haux rem_10 (fun u hu => by have := (List.mem_filter.mp hu).2; simp at this; omega)
      simp only [rem_1, List.map_append, multiset_coe_append_eq, h1lp, h10]
    have hb_of_split : ∀ (p1_items p3_items : List (ℕ × ℕ)) (out0 out1 out2 : List ℕ),
        (p1_items : Multiset (ℕ × ℕ)) + (p3_items : Multiset (ℕ × ℕ)) = (rest_other : Multiset (ℕ × ℕ)) →
        ((out0 ++ out1 ++ out2 : List ℕ) : Multiset ℕ) = (out_lps : Multiset ℕ) →
        ({W0.1 + 2 * W0.2, W1.1 + 2 * W1.2} : Multiset ℕ) +
        (p1_items.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) +
        Multiset.replicate (e2 - 1) 2 +
        (p3_items.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) +
        ((out0 ++ out1 ++ out2).map (fun lp => 1 + 2 * lp) : Multiset ℕ) +
        Multiset.replicate U_unlp 1 = b := by
      intro p1_items p3_items out0 out1 out2 hp_ms ho_ms
      have h1 : (p1_items.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) +
          (p3_items.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) + Multiset.replicate (e2 - 1) 2 =
          (rem_ge2.map (fun u => u.1 + 2 * u.2) : Multiset ℕ) := by
        have hm := congrArg (fun ms : Multiset (ℕ × ℕ) => ms.map (fun u => u.1 + 2 * u.2))
          (hp_ms.symm ▸ hrest_ms : (p1_items : Multiset (ℕ × ℕ)) + (p3_items : Multiset (ℕ × ℕ)) +
            Multiset.replicate (e2 - 1) (2, 0) = (rem_ge2 : Multiset (ℕ × ℕ)))
        simpa using hm
      have h2 : ((out0 ++ out1 ++ out2).map (fun lp => 1 + 2 * lp) : Multiset ℕ) =
          (out_lps.map (fun lp => 1 + 2 * lp) : Multiset ℕ) := by
        have := congrArg (fun ms : Multiset ℕ => ms.map (fun lp => 1 + 2 * lp)) ho_ms
        simpa using this
      rw [h2, ← hb_eq', List.map_append, multiset_coe_append_eq, hrem1_ms_b, ← h1]; abel
    have hs_rest : W0.2 + W1.2 + ((rest_other.map Prod.snd).sum + out_lps.sum) = s := by
      simp only [List.map_append, List.sum_append, hrem1_snd] at hlp_tot'
      rw [hrest_snd]; exact hlp_tot'
    let hfinish_2B2 := h2r1_h1_s2B_finish (by dsimp only [e2]; clear * -; omega) hU hc1 hdA hdC hW0_3 hW1_3
      (fun u hu => (hge2_prop u (hrest_in_ge2 u hu)).1) hs_rest hS_rest hR_tot hb_of_split
    -- Dispatch `W_lp = 0` vs `W_lp ≥ 1 ∧ base_lp = 0` vs `W_lp ≥ 1 ∧ 1 ≤ base_lp`!
    by_cases hW0 : W_lp = 0
    · have hout_nil : out_lps = [] := List.eq_nil_of_length_eq_zero hW0
      have hno_out : ¬ (∃ u ∈ rem, u.1 = 1 ∧ 1 ≤ u.2) := by
        rintro ⟨u, hu, hu1, hu2⟩
        have hmem : u ∈ rem_1lp := List.mem_filter.mpr ⟨hu, by simp [hu1, hu2]⟩
        have hlen : 1 ≤ rem_1lp.length := List.length_pos_of_mem hmem
        clear * - hW0 hW_eq hlen; omega
      have heb_lp_pos : 1 ≤ ((W0.1 - 3) + (W1.1 - 3)) + (W0.2 + W1.2) := by
        by_contra h0; exact hno_out (hzero_out ⟨by clear * - h0; omega, by clear * - h0; omega⟩)
      have hs_eq : (rest_other.map Prod.snd).sum + (W0.2 + W1.2) = s := by
        simp only [List.map_append, List.sum_append, hrem1_snd, hout_nil, List.sum_nil, add_zero] at hlp_tot'
        rw [hrest_snd]; clear * - hlp_tot'; omega
      have hM3 : 3 ≤ M := by dsimp only [M]; clear * -; omega
      rcases s2b_find_Wlp0 hp2 hpq hqt hU hc1 hM3 hM_lt he2_eq hrest_len
        (fun u hu => (hge2_prop u (hrest_in_ge2 u hu)).1)
        (by rw [hW0, zero_add] at hS_rest; exact hS_rest) hs_eq hs1
        (by rw [hout_nil] at hR_tot; simp only [List.map_nil, List.sum_nil, add_zero] at hR_tot; clear * - hR_tot hs_eq; omega)
        heb_lp_pos
        (fun u hu => hdom_all heb_lp_pos u (hge2_prop u (hrest_in_ge2 u hu)).2 (hge2_prop u (hrest_in_ge2 u hu)).1) with
        ⟨e1, e3, p1_items, p3_items, he1, he3, he123, hep, heq, het, hp1_len, hp3_len, hp_ms, hbox⟩
      have hP_sum : (p1_items.map (fun u => u.1 - 2)).sum + (p3_items.map (fun u => u.1 - 2)).sum =
          (rest_other.map (fun u => u.1 - 2)).sum := by
        have := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map (fun u => u.1 - 2)).sum) hp_ms
        simp at this; exact this
      exact hfinish_2B2 e1 e3 [] [] [] p1_items p3_items he1 he3 he123
        (by simp [hout_nil]) (by simp) (by simp) (by simp) hep heq het hp1_len hp3_len hp_ms
        (by
          simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.sub_zero, add_zero, zero_add]
          exact ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, hbox.2.2.2.2.1, hbox.2.2.2.2.2,
            by clear * - hP_sum hS_rest hW0; omega,
            by clear * - hP_sum hS_rest hW0; omega,
            Or.inl (by clear * - hs_eq hs1; omega)⟩)
    · have hW_pos : 1 ≤ W_lp := by clear * - hW0; omega
      have hex_out : ∃ u ∈ rem, u.1 = 1 ∧ 1 ≤ u.2 := by
        have hne : rem_1lp ≠ [] := List.ne_nil_of_length_pos (by clear * - hW_pos hW_eq; omega)
        rcases List.exists_mem_of_ne_nil _ hne with ⟨u, hu⟩
        have hf := List.mem_filter.mp hu; simp at hf; exact ⟨u, hf.1, hf.2.1, hf.2.2⟩
      rcases hout_all hex_out with ⟨hW0_4, hW1_4, hrem_le3, hout_b, h3_b, h2_b⟩
      have hrest_23 : ∀ u ∈ rest_other, u.1 = 2 ∨ u.1 = 3 := fun u hu => by
        have h1 := hge2_prop u (hrest_in_ge2 u hu)
        have h3 := hrem_le3 u h1.2; clear * - h1 h3; omega
      have hout_pos : ∀ lp ∈ out_lps, 1 ≤ lp := fun lp hlp => by
        rcases List.mem_map.mp hlp with ⟨u, hu, rfl⟩
        have := (List.mem_filter.mp hu).2; simp at this; exact this.2
      have hout_bound : ∀ lp ∈ out_lps, lp ≤ W0.2 + 1 ∧ lp ≤ W1.2 + 1 ∧
          (2 ≤ lp → ∀ u ∈ rest_other, u.1 = 3 → 1 ≤ u.2) := fun lp hlp => by
        rcases List.mem_map.mp hlp with ⟨u, hu, rfl⟩
        have hf := List.mem_filter.mp hu; simp at hf
        have hb' := hout_b u hf.1 hf.2.1 hf.2.2
        exact ⟨hb'.1, hb'.2.1, fun h2 v hv hv3 => hb'.2.2 h2 v (hge2_prop v (hrest_in_ge2 v hv)).2 hv3⟩
      by_cases hbase0 : (rest_other.map Prod.snd).sum = 0
      · have hrest_snd0 : ∀ u ∈ rest_other, u.2 = 0 := fun u hu => by
          have hle : u.2 ≤ (rest_other.map Prod.snd).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨u, hu, rfl⟩)
          clear * - hle hbase0; omega
        have hout_all1 : ∀ lp ∈ out_lps, lp = 1 := fun lp hlp => by
          by_contra hne
          have h2 : 2 ≤ lp := by have := hout_pos lp hlp; clear * - this hne; omega
          have hex3 : ∃ u ∈ rest_other, u.1 = 3 := by
            by_contra hall; push Not at hall
            have haux : ∀ l : List (ℕ × ℕ), (∀ u ∈ l, u.1 ≠ 3) → (∀ u ∈ l, u.1 = 2 ∨ u.1 = 3) →
                (l.map (fun u => u.1 - 2)).sum = 0 := by
              clear * -; intro l hne3 h23; induction l with | nil => simp | cons a tl iht =>
                have ha := h23 a (by simp); have h3a := hne3 a (by simp)
                have htl := iht (fun x hx => hne3 x (List.mem_cons_of_mem _ hx))
                  (fun x hx => h23 x (List.mem_cons_of_mem _ hx))
                simp; omega
            have hz := haux rest_other hall hrest_23
            clear * - hz hS_rest hW0_4 hW1_4 hW_pos hU hc1; omega
          rcases hex3 with ⟨u, hu, hu3⟩
          have h1 := (hout_bound lp hlp).2.2 h2 u hu hu3
          have h0 := hrest_snd0 u hu; clear * - h1 h0; omega
        have hout_rep : (out_lps : Multiset ℕ) = Multiset.replicate W_lp 1 := by
          have haux : ∀ l : List ℕ, (∀ lp ∈ l, lp = 1) → (l : Multiset ℕ) = Multiset.replicate l.length 1 := by
            clear * -; intro l hall; induction l with | nil => simp | cons a tl iht =>
              rw [hall a (by simp), multiset_coe_cons_eq, List.length_cons, Multiset.replicate_succ,
                iht (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
          exact haux out_lps hout_all1
        have hout_sum_eq : (out_lps.map (2 + ·)).sum = 3 * W_lp := by
          have := congrArg (fun ms : Multiset ℕ => (ms.map (2 + ·)).sum) hout_rep; simp at this; clear * - this; omega
        rcases s2b_find_baselp0 hp2 hpq hqt hU hc1 hW_pos (by clear * - hW0_4 hW1_4; omega) hM_lt he2_eq hrest_len
          (fun u hu => ⟨hrest_23 u hu, hrest_snd0 u hu⟩) hS_rest
          (by rw [hout_sum_eq, hbase0, add_zero] at hR_tot; exact hR_tot) with
          ⟨e1, e3, w0, w1, w2, p1_items, p3_items, he1, he3, he123, hw_tot, h30, h31, h32,
           hep, heq, het, hp1_len, hp3_len, hp_ms, hbox⟩
        have hrep_c : ∀ k, ((List.replicate k 1).map (2 + ·)).sum = 3 * k := by
          clear * -; intro k; induction k with | zero => simp | succ k ih => simp [List.replicate_succ]; omega
        have hp1_lp0 : (p1_items.map Prod.snd).sum = 0 := by
          have := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map Prod.snd).sum) hp_ms; simp [hbase0] at this; clear * - this; omega
        have hp3_lp0 : (p3_items.map Prod.snd).sum = 0 := by
          have := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map Prod.snd).sum) hp_ms; simp [hbase0] at this; clear * - this; omega
        have ho_ms : (((List.replicate w0 1 ++ List.replicate w1 1 ++ List.replicate w2 1 : List ℕ) : Multiset ℕ)) =
            (out_lps : Multiset ℕ) := by
          rw [hout_rep]; simp only [multiset_coe_append_eq, Multiset.coe_replicate, ← Multiset.replicate_add, hw_tot]
        exact hfinish_2B2 e1 e3 (List.replicate w0 1) (List.replicate w1 1) (List.replicate w2 1)
          p1_items p3_items he1 he3 he123 ho_ms
          (by rw [hrep_c]; exact h30) (by rw [hrep_c]; exact h31) (by rw [hrep_c]; exact h32)
          hep heq het hp1_len hp3_len hp_ms
          (by
            simp only [hrep_c, List.length_replicate, hp1_lp0, hp3_lp0, add_zero, Nat.zero_le, true_and]
            exact ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, hbox.2.2.2.2.1, hbox.2.2.2.2.2.1,
              by rcases hbox.2.2.2.2.2.2 with h | h | h
                 · exact Or.inl (by clear * - h; omega)
                 · exact Or.inr (Or.inl h)
                 · exact Or.inr (Or.inr h)⟩)
      · have hbase_pos : 1 ≤ (rest_other.map Prod.snd).sum := by clear * - hbase0; omega
        rcases s2b_find_Wlp_pos hp2 hpq hqt hU hc1 hW_pos hout_pos hW0_3 hW0_4 hW1_3 hW1_4
          hM_lt he2_eq hrest_len hrest_23 hout_bound
          (fun u hu hu3 => h3_b u (hge2_prop u (hrest_in_ge2 u hu)).2 hu3)
          (fun u hu hu2 => h2_b u (hge2_prop u (hrest_in_ge2 u hu)).2 hu2)
          hS_rest hbase_pos hR_tot with
          ⟨e1, e3, out0, out1, out2, p1_items, p3_items, he1, he3, he123, ho_ms, ho0, ho1, ho2,
           hep, heq, het, hp1_len, hp3_len, hp_ms, hbox⟩
        have hw_tot : out0.length + out1.length + out2.length = W_lp := by
          have := congrArg Multiset.card ho_ms; simp at this; dsimp only [W_lp]; clear * - this; omega
        have hP_sum : (p1_items.map (fun u => u.1 - 2)).sum + (p3_items.map (fun u => u.1 - 2)).sum =
            (rest_other.map (fun u => u.1 - 2)).sum := by
          have := congrArg (fun ms : Multiset (ℕ × ℕ) => (ms.map (fun u => u.1 - 2)).sum) hp_ms
          simp at this; exact this
        exact hfinish_2B2 e1 e3 out0 out1 out2 p1_items p3_items he1 he3 he123 ho_ms ho0 ho1 ho2
          hep heq het hp1_len hp3_len hp_ms
          ⟨hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2.1, hbox.2.2.2.2.1, hbox.2.2.2.2.2.1,
            by rcases hbox.2.2.2.2.2.2.2 with h | h <;> (clear * - h hP_sum hS_rest hw_tot hU hc1; omega),
            by have h0 := hbox.2.2.2.2.2.2.1; clear * - h0 hP_sum hS_rest hw_tot; omega,
            Or.inl (by clear * - hbase_pos; omega)⟩

private lemma h2r1_h1_stratum2 {d : ℕ} {a b c : Multiset ℕ}
    (ha : Branch d a) (hb : Branch d b) (hc : Branch d c)
    (ha4 : 4 ≤ a.card) (heuler : a.card + b.card + c.card = d + 2)
    (har3 : (a.filter (2 ≤ ·)).card = 3)
    (hbr3 : 3 ≤ (b.filter (2 ≤ ·)).card) (hcr3 : 3 ≤ (c.filter (2 ≤ ·)).card)
    (ha2le1 : a.count 2 ≤ 1) (h1b : 1 ∈ b) (h1c : 1 ∈ c)
    (hmax2 : (∀ x ∈ b, x ≤ 2) ∨ (∀ y ∈ c, y ≤ 2)) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z := by
  have hcore : ∀ (b' c' : Multiset ℕ),
      Branch d b' → Branch d c' → a.card + b'.card + c'.card = d + 2 →
      3 ≤ (b'.filter (2 ≤ ·)).card → 3 ≤ (c'.filter (2 ≤ ·)).card →
      1 ∈ b' → 1 ∈ c' → (∀ y ∈ c', y ≤ 2) →
      ∃ x y z : Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b' ∧ fullCycleType z = c' ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro b' c' hb' hc' heul' hrb' hrc' h1b' h1c' hcle2
    rcases a_split_r3 ha ha4 har3 ha2le1 with ⟨p, q, t, s, hp2, hpq, hq3, hqt, hs1, ha_eq, hdA, ha_card⟩
    let c2 := c'.count 2; let c1 := c'.count 1
    have hc1_pos : 1 ≤ c1 := Multiset.count_pos.mpr h1c'
    have hc'_eq : c' = Multiset.replicate c2 2 + Multiset.replicate c1 1 := by
      apply Multiset.ext.mpr; intro m
      rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
      by_cases hm2 : m = 2
      · subst hm2; simp [c2]
      · by_cases hm1 : m = 1
        · subst hm1; simp [c1]
        · rw [if_neg (by omega), if_neg (by omega), add_zero]
          exact Multiset.count_eq_zero.mpr (fun hm => by have := hc'.1 m hm; have := hcle2 m hm; omega)
    have hc'_card : c'.card = c2 + c1 := by rw [hc'_eq]; simp
    have hdC : 2 * c2 + c1 = d := by
      have := congrArg Multiset.sum hc'_eq; simp [hc'.2.1] at this; omega
    rw [ha_eq, hc'_eq]
    by_cases h2ge3 : 2 ≤ (b'.filter (3 ≤ ·)).card
    · exact h2r1_h1_s2B hp2 hpq hq3 hqt hs1 hc1_pos hdA hdC hb' h1b' hrb' h2ge3 (by omega)
    · -- `(b'.filter (3 ≤ ·)).card ≤ 1`; cannot be `0` by Euler + `s ≥ 1`, so `= 1` (Subcase 2A)!
      have hge3_pos : 1 ≤ (b'.filter (3 ≤ ·)).card := by
        by_contra h0
        have hble2 : ∀ x ∈ b', x ≤ 2 := fun x hx => by
          by_contra hgt
          have hmem : x ∈ b'.filter (3 ≤ ·) := Multiset.mem_filter.mpr ⟨hx, by omega⟩
          have := Multiset.card_pos_iff_exists_mem.mpr ⟨x, hmem⟩; omega
        have hcs := multiset_card_sum_12 hb'.1 hble2
        have hb1_pos : 1 ≤ b'.count 1 := Multiset.count_pos.mpr h1b'
        rw [hb'.2.1] at hcs; omega
      have hge3_eq1 : (b'.filter (3 ≤ ·)).card = 1 := by omega
      rcases Multiset.card_eq_one.mp hge3_eq1 with ⟨w, hw_filt⟩
      have hw_mem : w ∈ b'.filter (3 ≤ ·) := by rw [hw_filt]; simp
      have hw_b : w ∈ b' := (Multiset.mem_filter.mp hw_mem).1
      have hw3 : 3 ≤ w := (Multiset.mem_filter.mp hw_mem).2
      let b_rest := b'.filter (fun x => ¬ 3 ≤ x)
      have hb_sp : b' = w ::ₘ b_rest := by
        have h1 := (Multiset.filter_add_not (3 ≤ ·) b').symm
        rw [hw_filt, Multiset.singleton_add] at h1; exact h1
      have hbr_le2 : ∀ x ∈ b_rest, x ≤ 2 := fun x hx => by
        have := (Multiset.mem_filter.mp hx).2; omega
      have hbr_pos : ∀ x ∈ b_rest, 0 < x := fun x hx => hb'.1 x (Multiset.mem_filter.mp hx).1
      let b2 := b_rest.count 2; let b1 := b_rest.count 1
      have hbr_eq : b_rest = Multiset.replicate b2 2 + Multiset.replicate b1 1 := by
        apply Multiset.ext.mpr; intro m
        rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
        by_cases hm2 : m = 2
        · subst hm2; simp [b2]
        · by_cases hm1 : m = 1
          · subst hm1; simp [b1]
          · rw [if_neg (by omega), if_neg (by omega), add_zero]
            exact Multiset.count_eq_zero.mpr (fun hm => by have := hbr_pos m hm; have := hbr_le2 m hm; omega)
      have hb1_pos : 1 ≤ b1 := Multiset.count_pos.mpr (Multiset.mem_filter.mpr ⟨h1b', by omega⟩)
      have hrb_eq : (b'.filter (2 ≤ ·)).card = b2 + 1 := by
        rw [hb_sp, hbr_eq, Multiset.filter_cons_of_pos _ (by omega : 2 ≤ w), Multiset.filter_add]
        have hf2 : (Multiset.replicate b2 2).filter (2 ≤ ·) = Multiset.replicate b2 2 := by
          apply Multiset.ext.mpr; intro x; simp only [Multiset.count_filter, Multiset.count_replicate]
          split_ifs <;> omega
        have hf1 : (Multiset.replicate b1 1).filter (2 ≤ ·) = 0 := by
          apply Multiset.ext.mpr; intro x; simp only [Multiset.count_filter, Multiset.count_replicate, Multiset.count_zero]
          split_ifs <;> omega
        rw [hf2, hf1]; simp
      have hb'_card : b'.card = 1 + b2 + b1 := by rw [hb_sp, hbr_eq]; simp; omega
      have hb'_sum : w + 2 * b2 + b1 = d := by
        have := congrArg Multiset.sum (hb_sp.trans (by rw [hbr_eq]))
        simp [hb'.2.1] at this; omega
      let rb := b2 + 1
      have hrb3' : 3 ≤ rb := by omega
      have hb'_eq : b' = w ::ₘ (Multiset.replicate (rb - 1) 2 + Multiset.replicate b1 1) := by
        rw [hb_sp, hbr_eq]; simp [rb]
      rw [hb'_eq]
      exact h2r1_h1_s2A hp2 hpq hq3 hqt hs1 hdA hrb3' hb1_pos hc1_pos hdC (by omega) (by omega)
  rcases hmax2 with hble2 | hcle2
  · exact realizable_swap_bc (hcore c b hc hb (by omega) hcr3 hbr3 h1c h1b hble2)
  · exact hcore b c hb hc heuler hbr3 hcr3 h1b h1c hcle2

private lemma h1_main :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro d hd10 a b c ha hb hc ha4 hab hbc heuler hc6 har3 hbr2 hcr2 ha2le1 ⟨h1b, h1c⟩ h12
  by_cases hr2 : (b.filter (2 ≤ ·)).card = 2 ∨ (c.filter (2 ≤ ·)).card = 2
  · exact h2r1_h1_stratum1 hd10 ha hb hc ha4 hab hbc heuler hc6 har3 hbr2 hcr2 ha2le1 h1b h1c hr2
  · have hbr3 : 3 ≤ (b.filter (2 ≤ ·)).card := by clear * - hbr2 hr2; omega
    have hcr3 : 3 ≤ (c.filter (2 ≤ ·)).card := by clear * - hcr2 hr2; omega
    have hmax2 : (∀ x ∈ b, x ≤ 2) ∨ (∀ y ∈ c, y ≤ 2) := by
      rcases h12 with h | h | h | h
      · exact absurd (Or.inl h) hr2
      · exact absurd (Or.inr h) hr2
      · exact Or.inl h
      · exact Or.inr h
    exact h2r1_h1_stratum2 ha hb hc ha4 heuler har3 hbr3 hcr3 ha2le1 h1b h1c hmax2

end OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.P_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1.h1_main
