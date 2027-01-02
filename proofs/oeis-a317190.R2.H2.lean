import OMAReductions.R_oeis_a317190_R2
import Mathlib

open OMA.S_oeis_a317190

namespace OMA.P_oeis_a317190_R2_H2

variable {a : ℕ → ℕ → ℕ}

def Greedy (a : ℕ → ℕ → ℕ) : Prop :=
  ∀ r c, IsLeast {v : ℕ | ¬ Forbidden a r c v} (a r c)

lemma col_unique (ha : Greedy a) {r t c v : ℕ}
    (hr : a r c = v) (ht : a t c = v) : r = t := by
  have nr : ¬ Forbidden a r c v := hr ▸ (ha r c).1
  have nt : ¬ Forbidden a t c v := ht ▸ (ha t c).1
  rcases lt_trichotomy r t with h | h | h
  · exact False.elim (nt (Or.inl ⟨r, h, hr⟩))
  · exact h
  · exact False.elim (nr (Or.inl ⟨t, h, ht⟩))

lemma row_unique (ha : Greedy a) {r c i v : ℕ}
    (hc : a r c = v) (hi : a r i = v) : c = i := by
  have nc : ¬ Forbidden a r c v := hc ▸ (ha r c).1
  have ni : ¬ Forbidden a r i v := hi ▸ (ha r i).1
  rcases lt_trichotomy c i with h | h | h
  · exact False.elim (ni (Or.inr (Or.inl ⟨c, h, hc⟩)))
  · exact h
  · exact False.elim (nc (Or.inr (Or.inl ⟨i, h, hi⟩)))

lemma predecessor (ha : Greedy a) {r c v x : ℕ}
    (hr : a r c = v) (hx : x < r) :
    a x c < v ∨ ∃ i < c, ∃ t, a t i = v ∧
      (t = x ∨ x + i = t + c ∨ t + i = x + c) := by
  by_cases h : a x c < v
  · exact Or.inl h
  right
  have hf : Forbidden a x c v := by
    by_contra hn
    have he : a x c = v := le_antisymm ((ha x c).2 hn) (by omega)
    have := col_unique ha he hr
    omega
  rcases hf with ⟨y, hy, he⟩ | ⟨i, hi, he⟩ | ⟨d, hd, hdx, hdc, he⟩ | ⟨d, hd, hdc, he⟩
  · have := col_unique ha he hr
    omega
  · exact ⟨i, hi, x, he, Or.inl rfl⟩
  · exact ⟨c-d, by omega, x-d, he, Or.inr (Or.inl (by omega))⟩
  · exact ⟨c-d, by omega, x+d, he, Or.inr (Or.inr (by omega))⟩

lemma global_bound (ha : Greedy a) (c v r : ℕ) (hr : a r c = v) :
    r ≤ 2*c+v := by
  induction c using Nat.strong_induction_on generalizing v r with
  | h c ih =>
    induction v using Nat.strong_induction_on generalizing r with
    | h v jh =>
      by_contra! h
      rcases predecessor ha hr h with hl | ⟨i, hi, t, ht, he⟩
      · have := jh (a (2*c+v) c) hl (2*c+v) rfl
        omega
      · have := ih i hi v t ht
        omega

lemma relation_bound (S : Finset ℕ) (B : ℕ) (R : ℕ → ℕ → Prop)
    (hex : ∀ c ∈ S, ∃ i < B, R c i)
    (hinj : ∀ c ∈ S, ∀ d ∈ S, ∀ i, R c i → R d i → c = d) :
    S.card ≤ B := by
  classical
  choose! f hf hR using hex
  have hb : S.card ≤ (Finset.range B).card := by
    apply Finset.card_le_card_of_injOn f
    · intro c hc
      exact Finset.mem_range.mpr (hf c hc)
    · intro c hc d hd he
      exact hinj c hc d hd (f d) (he ▸ hR c hc) (hR d hd)
  simpa using hb

lemma cofinal_low (ha : Greedy a) (v N : ℕ) :
    ∃ c ≥ N, ∀ r, a r c = v → r ≤ c := by
  classical
  by_contra! h
  have hm : ∃ m ≤ N, ∀ i < N, a m i ≠ v := by
    by_contra! hn
    have hb := relation_bound (Finset.range (N+1)) N (fun m i => a m i = v)
      (by
        intro m hm
        have := Finset.mem_range.mp hm
        exact hn m (by omega))
      (by
        intro m _ k _ i hmi hki
        exact col_unique ha hmi hki)
    rw [Finset.card_range] at hb
    omega
  obtain ⟨m, hm, hmiss⟩ := hm
  let L := 4*N+v+4
  let S := Finset.Ico (2*N+1) (2*L-N)
  let R := fun c i : ℕ => if i < L then
    ∃ t, a t i = v ∧ t+i = m+c else a m c = i-L
  have hex : ∀ c ∈ S, ∃ i < L+v, R c i := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_Ico.mp hc
    obtain ⟨r, hr, hrc⟩ := h c (by omega)
    rcases predecessor ha hr (show m < r by omega) with hl | ⟨i, hi, t, ht, he⟩
    · refine ⟨L+a m c, by omega, ?_⟩
      simp [R]
    · have htbig : N ≤ i → i < t := by
        intro hNi
        obtain ⟨u, hu, hui⟩ := h i hNi
        have := col_unique ha hu ht
        omega
      have heq : t+i = m+c := by
        rcases he with he | he | he
        · subst t
          by_cases hNi : i < N
          · exact False.elim (hmiss i hNi ht)
          · have := htbig (by omega)
            omega
        · by_cases hNi : i < N
          · omega
          · have := htbig (by omega)
            omega
        · exact he
      have hiL : i < L := by
        by_cases hNi : i < N
        · unfold L
          omega
        · have := htbig (by omega)
          omega
      refine ⟨i, by omega, ?_⟩
      simp only [R, if_pos hiL]
      exact ⟨t, ht, heq⟩
  have hinj : ∀ c ∈ S, ∀ d ∈ S, ∀ i, R c i → R d i → c = d := by
    intro c _ d _ i hc hd
    by_cases hi : i < L
    · simp only [R, if_pos hi] at hc hd
      obtain ⟨t, ht, he⟩ := hc
      obtain ⟨u, hu, hf⟩ := hd
      have := col_unique ha ht hu
      omega
    · simp only [R, if_neg hi] at hc hd
      exact row_unique ha hc hd
  have hb := relation_bound S (L+v) R hex hinj
  simp only [S, Nat.card_Ico, L] at hb
  omega

lemma eventual_bound (ha : Greedy a) (v : ℕ) :
    ∀ k : ℕ, ∃ N : ℕ, ∀ c ≥ N, ∀ r, a r c = v → r+k ≤ 2*c+v := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro k
    induction k with
    | zero =>
      exact ⟨0, fun c _ r hr => by simpa using global_bound ha c v r hr⟩
    | succ k hk =>
      obtain ⟨N, hN⟩ := hk
      have hsmall : ∃ M : ℕ, ∀ u < v, ∀ c ≥ M, ∀ r, a r c = u → r+(k+1) ≤ 2*c+u := by
        choose! f hf using (show ∀ u < v, ∃ M : ℕ, ∀ c ≥ M, ∀ r, a r c = u → r+(k+1) ≤ 2*c+u from
          fun u hu => ih u hu (k+1))
        refine ⟨(Finset.range v).sup f, ?_⟩
        intro u hu c hc r hr
        exact hf u hu c (le_trans (Finset.le_sup (f := f) (Finset.mem_range.mpr hu)) hc) r hr
      obtain ⟨M, hM⟩ := hsmall
      obtain ⟨C, hC, hlow⟩ := cofinal_low ha v (N+M+k+2)
      refine ⟨C, ?_⟩
      intro c hc
      induction c, hc using Nat.le_induction with
      | base =>
        intro r hr
        have := hlow r hr
        omega
      | succ c hc jh =>
        intro r hr
        have htop := hN (c+1) (by omega) r hr
        by_contra! hbad
        have hrpos : 0 < r := by omega
        rcases predecessor ha hr (show r-1 < r by omega) with hl | ⟨i, hi, t, ht, he⟩
        · have := hM _ hl (c+1) (by omega) (r-1) rfl
          omega
        · by_cases hie : i = c
          · subst i
            have := jh t ht
            omega
          · by_cases hNi : N ≤ i
            · have := hN i hNi t ht
              omega
            · have := global_bound ha i v t ht
              omega

end OMA.P_oeis_a317190_R2_H2

open OMA.P_oeis_a317190_R2_H2 in
theorem OMA.solution : OMA.R_oeis_a317190_R2.H2 := by
  unfold OMA.R_oeis_a317190_R2.H2
  intro a ha v
  obtain ⟨N, hN⟩ := eventual_bound (a := a) ha v v
  refine ⟨N+v, ?_⟩
  intro s hs
  refine Nat.le_trans (Nat.mul_le_mul_left 2 (le_of_eq (Finset.card_eq_zero.mpr ?_))) (by simp)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro n hn
  obtain ⟨_, d, hd, hsd, he, hsteep, hw⟩ := Finset.mem_filter.mp hn
  have := hN (n-d) (by omega) (n+d) he
  omega
