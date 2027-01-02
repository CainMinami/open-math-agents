import OMAStatements.S_arxiv_1805_12297_c2
import Mathlib

/-!
Proof of arxiv-1805.12297-c2. Source of the statement: Rahul Singh, Conormal Varieties on the Cominuscule
Grassmannian - II, https://arxiv.org/abs/1805.12297 (type A, set-theoretically). The idea to lift a point `(V, x)` to a
flag which `x` moves into itself is the one of that paper; the rank conditions, the construction of the flag and the
limit argument are our own.

Let `r j = m_w(j, d)` and `c j = j - r j`.
1. On the conormal bundle of the cell, `dim (x E(j) / (x E(j) ∩ E(a))) ≤ (c j - c i) + (r i - r a)` for `a ≤ i ≤ j`.
   These are bounds for ranks of blocks of `x`, hence they hold on the closure, and they only involve `x`.
2. If `V` is in `X_w`, `im x ⊆ V ⊆ ker x` and `x` satisfies these bounds, there is a flag
   `W 0 ⊆ ... ⊆ W n = V = W' 0 ⊆ ... ⊆ W' n` with `dim W j = r j`, `dim W' j = d + c j`, `W j ⊆ E(j) ⊆ W' j`,
   `x (W' j) ⊆ W j` and the Schubert conditions for the `W' j`.
3. If `V ∩ E(j) = W j` for all `j` then `(V, x)` is on the conormal bundle of the cell. Otherwise a transvection
   `1 + t N` moves the flag, for all `t ≠ 0`, to a flag of the same kind in more general position. By induction
   the moved points are in the closure, and a polynomial in `t` which vanishes for `t ≠ 0` vanishes at `0`.
-/

namespace C2aux

open Module

/-! ### Dimension counts -/

section Dim

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem fr_mono {S T : Submodule K E} (h : S ≤ T) : finrank K S ≤ finrank K T :=
  Submodule.finrank_mono h

theorem eq_of_fr {S T : Submodule K E} (h : S ≤ T) (h2 : finrank K T ≤ finrank K S) : S = T :=
  Submodule.eq_of_le_of_finrank_le h h2

theorem fr_bot_of {S : Submodule K E} (h : finrank K S = 0) : S = ⊥ :=
  Submodule.finrank_eq_zero.mp h

theorem sup_inf (S T : Submodule K E) :
    finrank K (S ⊔ T : Submodule K E) + finrank K (S ⊓ T : Submodule K E) = finrank K S + finrank K T :=
  Submodule.finrank_sup_add_finrank_inf_eq S T

/-- Rank-nullity on a subspace. -/
theorem rn {F : Type*} [AddCommGroup F] [Module K F] (x : E →ₗ[K] F) (S : Submodule K E) :
    finrank K (S.map x) + finrank K (S ⊓ LinearMap.ker x : Submodule K E) = finrank K S := by
  have h := LinearMap.finrank_range_add_finrank_ker (x.domRestrict S)
  have h1 : LinearMap.range (x.domRestrict S) = S.map x := by
    rw [LinearMap.domRestrict, LinearMap.range_comp, Submodule.range_subtype]
  have h2 : (LinearMap.ker (x.domRestrict S)).map S.subtype = S ⊓ LinearMap.ker x := by
    ext u
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.subtype_apply, Submodule.mem_inf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hu, hx⟩
      exact ⟨⟨u, hu⟩, hx, rfl⟩
  have h3 : finrank K (LinearMap.ker (x.domRestrict S)) =
      finrank K (S ⊓ LinearMap.ker x : Submodule K E) := by
    rw [← h2]
    exact (Submodule.finrank_map_subtype_eq S _).symm
  rw [h1, h3] at h
  exact h

theorem comap_dim (x : E →ₗ[K] E) (W F : Submodule K E) :
    finrank K (W.comap x ⊓ F : Submodule K E) + finrank K (F.map x) =
      finrank K F + finrank K (W ⊓ F.map x : Submodule K E) := by
  have h1 := rn x F
  have h2 := rn x (W.comap x ⊓ F)
  have h3 : (W.comap x ⊓ F).map x = W ⊓ F.map x := by
    ext u
    simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_comap]
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨h1, y, h2, rfl⟩
    · rintro ⟨h1, y, h2, rfl⟩
      exact ⟨y, ⟨h1, h2⟩, rfl⟩
  have h4 : (W.comap x ⊓ F) ⊓ LinearMap.ker x = F ⊓ LinearMap.ker x := by
    ext u
    simp only [Submodule.mem_inf, Submodule.mem_comap, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨_, h2⟩, h3⟩
      exact ⟨h2, h3⟩
    · rintro ⟨h2, h3⟩
      exact ⟨⟨by rw [h3]; exact W.zero_mem, h2⟩, h3⟩
  rw [h3, h4] at h2
  omega

theorem exists_functional {S : Submodule K E} {v : E} (hv : v ∉ S) :
    ∃ φ : E →ₗ[K] K, φ v ≠ 0 ∧ ∀ u ∈ S, φ u = 0 := by
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_le_ker_of_notMem hv
  exact ⟨φ, h1, fun u hu => h2 hu⟩

theorem fr_sup_span {U : Submodule K E} {v : E} (hv : v ∉ U) :
    finrank K (U ⊔ Submodule.span K {v} : Submodule K E) = finrank K U + 1 := by
  have h := sup_inf U (Submodule.span K {v})
  have h0 : v ≠ 0 := fun h => hv (h ▸ U.zero_mem)
  have h1 : finrank K (Submodule.span K {v}) = 1 := finrank_span_singleton h0
  have h2 : U ⊓ Submodule.span K {v} = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨hu, hu2⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu2
    by_cases ha : a = 0
    · simp [ha]
    · exact absurd ((U.smul_mem_iff ha).mp hu) hv
  rw [h2, finrank_bot] at h
  omega

theorem exists_hyper {L U : Submodule K E} (hL : L ≤ U) (hne : L ≠ U) :
    ∃ H : Submodule K E, L ≤ H ∧ H ≤ U ∧ finrank K H + 1 = finrank K U := by
  obtain ⟨v, hvU, hvL⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hL hne)
  obtain ⟨φ, h1, h2⟩ := exists_functional hvL
  refine ⟨U ⊓ LinearMap.ker φ, le_inf hL (fun u hu => h2 u hu), inf_le_left, ?_⟩
  have h3 := rn φ U
  have h4 : finrank K (U.map φ) ≤ 1 := by
    calc finrank K (U.map φ) ≤ finrank K K := Submodule.finrank_le _
      _ = 1 := finrank_self K
  have h5 : finrank K (U ⊓ LinearMap.ker φ : Submodule K E) < finrank K U := by
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne inf_le_left (fun h => h1 ?_)
    have : v ∈ U ⊓ LinearMap.ker φ := by
      rw [h]
      exact hvU
    exact this.2
  omega

theorem hyper_inf {H U T : Submodule K E} (hH : H ≤ U) (hd : finrank K H + 1 = finrank K U) (hT : T ≤ U) :
    finrank K T ≤ finrank K (H ⊓ T : Submodule K E) + 1 := by
  have h := sup_inf H T
  have h2 : finrank K (H ⊔ T : Submodule K E) ≤ finrank K U := fr_mono (sup_le hH hT)
  omega

end Dim

/-- The numerical data of a Schubert variety: `r j + c j = j`, each step raises exactly one of the two. -/
structure Num (r c : ℕ → ℕ) (n : ℕ) : Prop where
  r0 : r 0 = 0
  add : ∀ j ≤ n, r j + c j = j
  step : ∀ j < n, (r (j + 1) = r j ∧ c (j + 1) = c j + 1) ∨ (r (j + 1) = r j + 1 ∧ c (j + 1) = c j)

theorem Num.monoR {r c : ℕ → ℕ} {n : ℕ} (h : Num r c n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : r i ≤ r j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have := ih (by omega)
    rcases h.step j (by omega) with h1 | h1 <;> omega

theorem Num.monoC {r c : ℕ → ℕ} {n : ℕ} (h : Num r c n) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : c i ≤ c j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have := ih (by omega)
    rcases h.step j (by omega) with h1 | h1 <;> omega

theorem exists_greatest (P : ℕ → Prop) (N : ℕ) (h0 : P 0) :
    ∃ a ≤ N, P a ∧ ∀ b ≤ N, a < b → ¬ P b := by
  classical
  refine ⟨Nat.findGreatest P N, Nat.findGreatest_le N, Nat.findGreatest_spec (Nat.zero_le N) h0, ?_⟩
  intro b hb hab
  exact Nat.findGreatest_is_greatest hab hb

section Flags

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- A full flag `Ef 0 ⊆ ... ⊆ Ef n` in `E`. -/
structure Flag (Ef : ℕ → Submodule K E) (n : ℕ) : Prop where
  mono : Monotone Ef
  dim : ∀ j ≤ n, finrank K (Ef j) = j
  top : Ef n = ⊤

/-- The invariant of the downward construction of the first half of the flag. -/
structure InvR (r c : ℕ → ℕ) (n : ℕ) (Ef : ℕ → Submodule K E) (x : E →ₗ[K] E) (i : ℕ)
    (U : Submodule K E) : Prop where
  dim : finrank K U = r i
  sch : ∀ a ≤ i, r a ≤ finrank K (U ⊓ Ef a : Submodule K E)
  rk : ∀ a i' j, a ≤ i' → i' ≤ i → i' ≤ j → j ≤ n →
    finrank K ((Ef j).map x) + c i' + r a ≤
      finrank K (U ⊓ Ef a ⊓ (Ef j).map x : Submodule K E) + c j + r i'

theorem invR_step {r c : ℕ → ℕ} {n : ℕ} (hr : Num r c n) {Ef : ℕ → Submodule K E} (hE : Flag Ef n)
    {x : E →ₗ[K] E} {i : ℕ} (hi : i < n) {U : Submodule K E} (hU : InvR r c n Ef x (i + 1) U) :
    ∃ H ≤ U, InvR r c n Ef x i H := by
  rcases hr.step i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨U, le_rfl, ?_, ?_, ?_⟩
    · rw [hU.dim, h1]
    · exact fun a ha => hU.sch a (by omega)
    · exact fun a i' j h3 h4 h5 h6 => hU.rk a i' j h3 (by omega) h5 h6
  · have hE0 : Ef 0 = ⊥ := fr_bot_of (hE.dim 0 (Nat.zero_le _))
    obtain ⟨s, hsi, hs, hsmax⟩ := exists_greatest
      (fun a => finrank K (U ⊓ Ef a : Submodule K E) = r a) i (by
        show finrank K (U ⊓ Ef 0 : Submodule K E) = r 0
        rw [hE0, inf_bot_eq, finrank_bot, hr.r0])
    have hrs : r s ≤ r i := hr.monoR hsi hi.le
    have hUs : U ⊓ Ef s ≠ U := by
      intro h
      have h3 : finrank K (U ⊓ Ef s : Submodule K E) = r s := hs
      rw [h, hU.dim] at h3
      omega
    obtain ⟨t, htn, ht, htmax⟩ := exists_greatest
      (fun j => U ⊓ Ef s ⊔ U ⊓ (Ef j).map x ≠ U) n (by
        show U ⊓ Ef s ⊔ U ⊓ (Ef 0).map x ≠ U
        rw [hE0, Submodule.map_bot, inf_bot_eq, sup_bot_eq]
        exact hUs)
    obtain ⟨H, hLH, hHU, hHd⟩ := exists_hyper (sup_le inf_le_left inf_le_left) ht
    have hsH : U ⊓ Ef s ≤ H := le_sup_left.trans hLH
    have htH : U ⊓ (Ef t).map x ≤ H := le_sup_right.trans hLH
    refine ⟨H, hHU, ?_, ?_, ?_⟩
    · have := hU.dim
      omega
    · intro a ha
      by_cases has : a ≤ s
      · have h3 : U ⊓ Ef a ≤ H ⊓ Ef a :=
          le_inf ((inf_le_inf_left U (hE.mono has)).trans hsH) inf_le_right
        exact (hU.sch a (by omega)).trans (fr_mono h3)
      · have h3 : finrank K (U ⊓ Ef a : Submodule K E) ≠ r a := hsmax a ha (by omega)
        have h4 := hU.sch a (by omega)
        have h5 := hyper_inf hHU hHd (T := U ⊓ Ef a) inf_le_left
        rw [← inf_assoc, inf_eq_left.mpr hHU] at h5
        omega
    · intro a i' j hai hii hij hjn
      have h0 := hU.rk a i' j hai (by omega) hij hjn
      by_cases hsub : U ⊓ Ef a ⊓ (Ef j).map x ≤ H
      · have h3 : U ⊓ Ef a ⊓ (Ef j).map x ≤ H ⊓ Ef a ⊓ (Ef j).map x :=
          le_inf (le_inf hsub (inf_le_left.trans inf_le_right)) inf_le_right
        have := fr_mono h3
        omega
      · have has : s < a := by
          by_contra hcon
          push Not at hcon
          exact hsub ((inf_le_left.trans (inf_le_inf_left U (hE.mono hcon))).trans hsH)
        have hjt : t < j := by
          by_contra hcon
          push Not at hcon
          refine hsub (le_trans ?_ htH)
          exact le_inf (inf_le_left.trans inf_le_left)
            (inf_le_right.trans (Submodule.map_mono (hE.mono hcon)))
        have hUeq : U ⊓ Ef s ⊔ U ⊓ (Ef j).map x = U := by
          by_contra hcon
          exact htmax j hjn hjt hcon
        have h3 : finrank K (U ⊓ Ef a : Submodule K E) ≠ r a := hsmax a (by omega) has
        have h4 := hU.sch a (by omega)
        have h5 : U ⊓ Ef s ⊔ U ⊓ Ef a ⊓ (Ef j).map x = U ⊓ Ef a := by
          apply le_antisymm
          · exact sup_le (inf_le_inf_left U (hE.mono has.le)) inf_le_left
          · rintro u ⟨huU, hua⟩
            have hu2 : u ∈ U ⊓ Ef s ⊔ U ⊓ (Ef j).map x := hUeq.symm ▸ huU
            obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hu2
            have hpa : p ∈ Ef a := hE.mono has.le hp.2
            have hqa : q ∈ Ef a := by
              have := (Ef a).sub_mem hua hpa
              simpa using this
            exact Submodule.add_mem_sup hp ⟨⟨hq.1, hqa⟩, hq.2⟩
        have h6 := sup_inf (U ⊓ Ef s) (U ⊓ Ef a ⊓ (Ef j).map x)
        have h7 : (U ⊓ Ef s) ⊓ (U ⊓ Ef a ⊓ (Ef j).map x) = U ⊓ Ef s ⊓ (Ef j).map x := by
          apply le_antisymm
          · exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
          · exact le_inf inf_le_left
              (le_inf (inf_le_left.trans (inf_le_inf_left U (hE.mono has.le))) inf_le_right)
        rw [h5, h7] at h6
        have h8 := hU.rk s i' j (by omega) (by omega) hij hjn
        have h9 := hyper_inf hHU hHd (T := U ⊓ Ef a ⊓ (Ef j).map x) (inf_le_left.trans inf_le_left)
        have h10 : H ⊓ (U ⊓ Ef a ⊓ (Ef j).map x) = H ⊓ Ef a ⊓ (Ef j).map x := by
          rw [← inf_assoc, ← inf_assoc, inf_eq_left.mpr hHU]
        rw [h10] at h9
        have hs' : finrank K (U ⊓ Ef s : Submodule K E) = r s := hs
        omega

theorem mono_of_step {W : ℕ → Submodule K E} {n : ℕ} (h : ∀ i < n, W i ≤ W (i + 1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n) : W i ≤ W j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega))

theorem rows {r c : ℕ → ℕ} {n : ℕ} (hr : Num r c n) {Ef : ℕ → Submodule K E} (hE : Flag Ef n)
    {x : E →ₗ[K] E} {V : Submodule K E} (hV : InvR r c n Ef x n V) :
    ∃ W : ℕ → Submodule K E, W n = V ∧ (∀ i < n, W i ≤ W (i + 1)) ∧
      ∀ i ≤ n, InvR r c n Ef x i (W i) := by
  have key : ∀ k ≤ n, ∃ W : ℕ → Submodule K E, W n = V ∧ (∀ i < n, n - k ≤ i → W i ≤ W (i + 1)) ∧
      ∀ i ≤ n, n - k ≤ i → InvR r c n Ef x i (W i) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => V, rfl, fun i _ _ => le_rfl, fun i hi hi2 => ?_⟩
      have : i = n := by omega
      subst this
      exact hV
    | succ k ih =>
      intro hk
      obtain ⟨W, hWn, hWm, hWi⟩ := ih (by omega)
      obtain ⟨H, hH1, hH2⟩ := invR_step hr hE (i := n - (k + 1)) (by omega)
        (U := W (n - (k + 1) + 1)) (hWi _ (by omega) (by omega))
      refine ⟨Function.update W (n - (k + 1)) H, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega)]
        exact hWn
      · intro i hi hi2
        by_cases h : i = n - (k + 1)
        · subst h
          rw [Function.update_self, Function.update_of_ne (by omega)]
          exact hH1
        · rw [Function.update_of_ne h, Function.update_of_ne (by omega)]
          exact hWm i hi (by omega)
      · intro i hi hi2
        by_cases h : i = n - (k + 1)
        · subst h
          rw [Function.update_self]
          exact hH2
        · rw [Function.update_of_ne h]
          exact hWi i hi (by omega)
  obtain ⟨W, h1, h2, h3⟩ := key n le_rfl
  exact ⟨W, h1, fun i hi => h2 i hi (by omega), fun i hi => h3 i hi (by omega)⟩

/-- The invariant of the upward construction of the second half of the flag. -/
structure InvC (r c : ℕ → ℕ) (n : ℕ) (Ef : ℕ → Submodule K E) (x : E →ₗ[K] E) (W : ℕ → Submodule K E)
    (i : ℕ) (U : Submodule K E) : Prop where
  dim : finrank K U = r n + c i
  ge : Ef i ≤ U
  map : U.map x ≤ W i
  sch : ∀ j, i ≤ j → j ≤ n → r j + c i ≤ finrank K (U ⊓ Ef j : Submodule K E)

theorem invC_step {r c : ℕ → ℕ} {n : ℕ} (hr : Num r c n) {Ef : ℕ → Submodule K E} (hE : Flag Ef n)
    {x : E →ₗ[K] E} {W : ℕ → Submodule K E} (hWm : ∀ i < n, W i ≤ W (i + 1))
    (hW : ∀ i ≤ n, InvR r c n Ef x i (W i)) {i : ℕ} (hi : i < n) {U : Submodule K E}
    (hU : InvC r c n Ef x W i U) :
    ∃ U', U ≤ U' ∧ InvC r c n Ef x W (i + 1) U' := by
  rcases hr.step i hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hWE : W (i + 1) ≤ Ef (i + 1) := by
      have h3 := (hW (i + 1) hi).sch (i + 1) le_rfl
      have h4 := eq_of_fr (inf_le_left : W (i + 1) ⊓ Ef (i + 1) ≤ W (i + 1)) (by
        rw [(hW (i + 1) hi).dim]; exact h3)
      exact inf_eq_left.mp h4
    have hWr : ∀ j, i + 1 ≤ j → j ≤ n → finrank K ((Ef j).map x) + c (i + 1) ≤
        finrank K (W (i + 1) ⊓ (Ef j).map x : Submodule K E) + c j := by
      intro j hj hjn
      have h3 := (hW (i + 1) hi).rk (i + 1) (i + 1) j le_rfl le_rfl hj hjn
      rw [inf_eq_left.mpr hWE] at h3
      omega
    have hUD : U ≤ (W (i + 1)).comap x :=
      Submodule.map_le_iff_le_comap.mp (hU.map.trans (hWm i hi))
    have hDd : ∀ j, i + 1 ≤ j → j ≤ n →
        r j + c (i + 1) ≤ finrank K ((W (i + 1)).comap x ⊓ Ef j : Submodule K E) := by
      intro j hj hjn
      have h3 := comap_dim x (W (i + 1)) (Ef j)
      have h4 := hWr j hj hjn
      have h5 := hE.dim j hjn
      have h6 := hr.add j hjn
      omega
    classical
    have hex : ∃ j, i + 1 ≤ j ∧ j ≤ n ∧ finrank K (U ⊓ Ef j : Submodule K E) = r j + c i :=
      ⟨n, hi, le_rfl, by rw [hE.top, inf_top_eq, hU.dim]⟩
    obtain ⟨hk1, hk2, hk3⟩ := Nat.find_spec hex
    have hkmin : ∀ j, i + 1 ≤ j → j ≤ n → finrank K (U ⊓ Ef j : Submodule K E) = r j + c i →
        Nat.find hex ≤ j := fun j a1 a2 a3 => Nat.find_min' hex ⟨a1, a2, a3⟩
    generalize Nat.find hex = k at hk1 hk2 hk3 hkmin
    have hnot : ¬ ((W (i + 1)).comap x ⊓ Ef k ≤ U) := by
      intro h
      have h3 := fr_mono (le_inf h (inf_le_right : (W (i + 1)).comap x ⊓ Ef k ≤ Ef k))
      have h4 := hDd k hk1 hk2
      omega
    obtain ⟨v, hv, hvU⟩ := SetLike.not_le_iff_exists.mp hnot
    have hsch : ∀ j, i + 1 ≤ j → j ≤ n →
        r j + c (i + 1) ≤ finrank K ((U ⊔ Submodule.span K {v}) ⊓ Ef j : Submodule K E) := by
      intro j hj hjn
      have h3 := hU.sch j (by omega) hjn
      by_cases h4 : finrank K (U ⊓ Ef j : Submodule K E) = r j + c i
      · have h5 := hkmin j hj hjn h4
        have h6 : (U ⊓ Ef j) ⊔ Submodule.span K {v} ≤ (U ⊔ Submodule.span K {v}) ⊓ Ef j := by
          refine sup_le (inf_le_inf_right _ le_sup_left) (le_inf le_sup_right ?_)
          rw [Submodule.span_singleton_le_iff_mem]
          exact hE.mono h5 hv.2
        have h7 := fr_mono h6
        rw [fr_sup_span (fun h : v ∈ U ⊓ Ef j => hvU h.1)] at h7
        omega
      · have h5 := fr_mono (inf_le_inf_right (Ef j) (le_sup_left : U ≤ U ⊔ Submodule.span K {v}))
        omega
    refine ⟨U ⊔ Submodule.span K {v}, le_sup_left, ?_, ?_, ?_, hsch⟩
    · rw [fr_sup_span hvU, hU.dim, h2]
      omega
    · have h3 := hsch (i + 1) le_rfl hi
      rw [hr.add (i + 1) hi] at h3
      have h4 := eq_of_fr (inf_le_right : (U ⊔ Submodule.span K {v}) ⊓ Ef (i + 1) ≤ Ef (i + 1)) (by
        rw [hE.dim (i + 1) hi]; exact h3)
      exact inf_eq_right.mp h4
    · rw [Submodule.map_le_iff_le_comap]
      refine sup_le hUD ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact hv.1
  · refine ⟨U, le_rfl, ?_, ?_, ?_, ?_⟩
    · rw [hU.dim, h2]
    · have h3 := hU.sch (i + 1) (by omega) hi
      have h4 := hr.add (i + 1) hi
      have h5 := eq_of_fr (inf_le_right : U ⊓ Ef (i + 1) ≤ Ef (i + 1)) (by
        rw [hE.dim (i + 1) hi]; omega)
      exact inf_eq_right.mp h5
    · exact hU.map.trans (hWm i hi)
    · intro j hj hjn
      rw [h2]
      exact hU.sch j (by omega) hjn

/-- A flag `W 0 ⊆ ... ⊆ W n = W' 0 ⊆ ... ⊆ W' n` which satisfies the conditions of the Schubert variety and
is moved into itself by `x` as on the conormal bundle. -/
structure FF (r c : ℕ → ℕ) (n : ℕ) (Ef : ℕ → Submodule K E) (x : E →ₗ[K] E) (W W' : ℕ → Submodule K E) :
    Prop where
  dim : ∀ i ≤ n, finrank K (W i) = r i
  le : ∀ i ≤ n, W i ≤ Ef i
  mono : ∀ i j, i ≤ j → j ≤ n → W i ≤ W j
  dim' : ∀ i ≤ n, finrank K (W' i) = r n + c i
  ge : ∀ i ≤ n, Ef i ≤ W' i
  mono' : ∀ i j, i ≤ j → j ≤ n → W' i ≤ W' j
  link : W' 0 = W n
  map : ∀ i ≤ n, (W' i).map x ≤ W i
  sch : ∀ i j, i ≤ j → j ≤ n → r j + c i ≤ finrank K (W' i ⊓ Ef j : Submodule K E)

theorem exists_FF {r c : ℕ → ℕ} {n : ℕ} (hr : Num r c n) {Ef : ℕ → Submodule K E} (hE : Flag Ef n)
    {x : E →ₗ[K] E} {V : Submodule K E} (hV : InvR r c n Ef x n V) (hker : V ≤ LinearMap.ker x) :
    ∃ W W' : ℕ → Submodule K E, W n = V ∧ FF r c n Ef x W W' := by
  obtain ⟨W, hWn, hWm, hWi⟩ := rows hr hE hV
  have hc0 : c 0 = 0 := by
    have := hr.add 0 (Nat.zero_le _)
    omega
  have hE0 : Ef 0 = ⊥ := fr_bot_of (hE.dim 0 (Nat.zero_le _))
  have key : ∀ k ≤ n, ∃ W' : ℕ → Submodule K E, W' 0 = V ∧ (∀ i < k, W' i ≤ W' (i + 1)) ∧
      ∀ i ≤ k, InvC r c n Ef x W i (W' i) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ => V, rfl, fun i _ => le_rfl, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this
      refine ⟨by rw [hV.dim, hc0, add_zero], by rw [hE0]; exact bot_le, ?_, ?_⟩
      · rw [Submodule.map_le_iff_le_comap]
        intro u hu
        have : x u = 0 := hker hu
        simp [this]
      · intro j _ hj
        rw [hc0, add_zero]
        exact hV.sch j hj
    | succ k ih =>
      intro hk
      obtain ⟨W', h0, h1, h2⟩ := ih (by omega)
      obtain ⟨U', h3, h4⟩ := invC_step hr hE hWm hWi (i := k) (by omega) (h2 k le_rfl)
      refine ⟨Function.update W' (k + 1) U', ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega)]
        exact h0
      · intro i hi
        by_cases h : i = k
        · subst h
          rw [Function.update_self, Function.update_of_ne (by omega)]
          exact h3
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact h1 i (by omega)
      · intro i hi
        by_cases h : i = k + 1
        · subst h
          rw [Function.update_self]
          exact h4
        · rw [Function.update_of_ne h]
          exact h2 i (by omega)
  obtain ⟨W', h0, h1, h2⟩ := key n le_rfl
  refine ⟨W, W', hWn, ?_⟩
  refine ⟨fun i hi => (hWi i hi).dim, ?_, fun i j hij hj => mono_of_step hWm hij hj,
    fun i hi => (h2 i hi).dim, fun i hi => (h2 i hi).ge, fun i j hij hj => mono_of_step h1 hij hj,
    h0.trans hWn.symm, fun i hi => (h2 i hi).map, fun i j hij hj => (h2 i (hij.trans hj)).sch j hij hj⟩
  intro i hi
  have h3 := (hWi i hi).sch i le_rfl
  have h4 := eq_of_fr (inf_le_left : W i ⊓ Ef i ≤ W i) (by rw [(hWi i hi).dim]; exact h3)
  exact inf_eq_left.mp h4

end Flags

end C2aux

namespace C2aux

open Module

/-! ### Moving a flag to a more general position -/

section Move

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- The map `1 + t N` for `N = φ(·) m` with `φ m = 0`, as a linear equivalence. -/
def shear (φ : E →ₗ[K] K) (m : E) (hm : φ m = 0) (t : K) : E ≃ₗ[K] E :=
  LinearEquiv.ofLinearMap (LinearMap.id + t • φ.smulRight m) (LinearMap.id - t • φ.smulRight m)
    (by
      ext u
      simp [hm])
    (by
      ext u
      simp [hm])

theorem shear_apply (φ : E →ₗ[K] K) (m : E) (hm : φ m = 0) (t : K) (u : E) :
    shear φ m hm t u = u + (t * φ u) • m := by
  simp [shear, smul_smul]

theorem shear_sub (φ : E →ₗ[K] K) (m : E) (hm : φ m = 0) (t : K) (u : E) :
    shear φ m hm t (u - (t * φ u) • m) = u := by
  rw [shear_apply]
  simp [hm]

/-- The conjugate of `x` by `1 + t N`. -/
def conjx (φ : E →ₗ[K] K) (m : E) (t : K) (x : E →ₗ[K] E) : E →ₗ[K] E :=
  (LinearMap.id + t • φ.smulRight m) ∘ₗ x ∘ₗ (LinearMap.id - t • φ.smulRight m)

theorem conjx_shear (φ : E →ₗ[K] K) (m : E) (hm : φ m = 0) (t : K) (x : E →ₗ[K] E) (u : E) :
    conjx φ m t x (shear φ m hm t u) = shear φ m hm t (x u) := by
  have h : (LinearMap.id - t • φ.smulRight m : E →ₗ[K] E) (shear φ m hm t u) = u := by
    rw [shear_apply]
    simp [hm, smul_smul]
  show (LinearMap.id + t • φ.smulRight m : E →ₗ[K] E)
    (x ((LinearMap.id - t • φ.smulRight m : E →ₗ[K] E) (shear φ m hm t u))) = _
  rw [h]
  rfl

theorem move {r c : ℕ → ℕ} {n : ℕ} (hr : Num r c n) {Ef : ℕ → Submodule K E} (hE : Flag Ef n)
    {x : E →ₗ[K] E} {W W' : ℕ → Submodule K E} (hF : FF r c n Ef x W W') {h i : ℕ} (hhi : h ≤ i)
    (hin : i < n) (hgood : ∀ a < h, W n ⊓ Ef a ≤ W a) (hi : W i ⊓ Ef h ≤ W h)
    (hbad : ¬ W (i + 1) ⊓ Ef h ≤ W h) :
    ∃ (φ : E →ₗ[K] K) (m : E), φ m = 0 ∧ ∀ t : K, t ≠ 0 →
      ∃ U U' : ℕ → Submodule K E, FF r c n Ef (conjx φ m t x) U U' ∧
        U n = (W n).map (LinearMap.id + t • φ.smulRight m) ∧
        (∀ a < h, U n ⊓ Ef a ≤ U a) ∧ U i ⊓ Ef h ≤ U h ∧
        finrank K (U (i + 1) ⊓ Ef h : Submodule K E) < finrank K (W (i + 1) ⊓ Ef h : Submodule K E) := by
  have hE0 : Ef 0 = ⊥ := fr_bot_of (hE.dim 0 (Nat.zero_le _))
  have hh : 1 ≤ h := by
    by_contra hcon
    have : h = 0 := by omega
    subst this
    apply hbad
    rw [hE0, inf_bot_eq]
    exact bot_le
  obtain ⟨v, hv, hvh⟩ := SetLike.not_le_iff_exists.mp hbad
  have hvi : v ∉ W i := fun h1 => hvh (hi ⟨h1, hv.2⟩)
  have hvS : v ∉ W i ⊔ Ef (h - 1) := by
    intro h1
    obtain ⟨u, hu, e, he, hue⟩ := Submodule.mem_sup.mp h1
    have h2 : e ∈ W (i + 1) := by
      have h3 : e = v - u := by rw [← hue]; abel
      rw [h3]
      exact Submodule.sub_mem _ hv.1 (hF.mono i (i + 1) (by omega) hin hu)
    have h4 : e ∈ W (h - 1) := hgood (h - 1) (by omega) ⟨hF.mono (i + 1) n hin le_rfl h2, he⟩
    apply hvi
    rw [← hue]
    exact Submodule.add_mem _ hu (hF.mono (h - 1) i (by omega) hin.le h4)
  have hm : ¬ (W' h ⊓ Ef (i + 1) ≤ W (i + 1) ⊔ Ef h) := by
    intro h1
    have h2 := fr_mono h1
    have h3 := hF.sch h (i + 1) (by omega) hin
    have h4 := sup_inf (W (i + 1)) (Ef h)
    have h5 : W h ≤ W (i + 1) ⊓ Ef h :=
      le_inf (hF.mono h (i + 1) (by omega) hin) (hF.le h (by omega))
    have h6 : finrank K (W h) < finrank K (W (i + 1) ⊓ Ef h : Submodule K E) :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h5 (fun h7 => hbad h7.symm.le))
    have h7 := hF.dim h (by omega)
    have h8 := hF.dim (i + 1) hin
    have h9 := hE.dim h (by omega)
    have h10 := hr.add h (by omega)
    omega
  obtain ⟨m, hm1, hm2⟩ := SetLike.not_le_iff_exists.mp hm
  have hvS' : v ∉ (W i ⊔ Ef (h - 1)) ⊔ Submodule.span K {m} := by
    intro h1
    obtain ⟨s, hs, q, hq, hsq⟩ := Submodule.mem_sup.mp h1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hq
    by_cases ha : a = 0
    · apply hvS
      rw [← hsq, ha, zero_smul, add_zero]
      exact hs
    · apply hm2
      have h2 : a • m = v - s := by rw [← hsq]; abel
      have h3 : a • m ∈ W (i + 1) ⊔ Ef h := by
        rw [h2]
        refine Submodule.sub_mem _ (Submodule.mem_sup_left hv.1) ?_
        exact (sup_le_sup (hF.mono i (i + 1) (by omega) hin) (hE.mono (by omega))) hs
      exact ((Submodule.smul_mem_iff _ ha).mp h3)
  obtain ⟨φ, hφv, hφ⟩ := exists_functional hvS'
  have hφm : φ m = 0 := hφ m (Submodule.mem_sup_right (Submodule.mem_span_singleton_self m))
  have hφW : ∀ j ≤ i, ∀ u ∈ W j, φ u = 0 := fun j hj u hu =>
    hφ u (Submodule.mem_sup_left (Submodule.mem_sup_left (hF.mono j i hj hin.le hu)))
  have hφE : ∀ j < h, ∀ u ∈ Ef j, φ u = 0 := fun j hj u hu =>
    hφ u (Submodule.mem_sup_left (Submodule.mem_sup_right (hE.mono (by omega) hu)))
  refine ⟨φ, m, hφm, fun t ht => ?_⟩
  have hfix : ∀ u, φ u = 0 → shear φ m hφm t u = u := by
    intro u hu
    rw [shear_apply, hu, mul_zero, zero_smul, add_zero]
  have hmE : ∀ j, i + 1 ≤ j → m ∈ Ef j := fun j hj => hE.mono hj hm1.2
  have hmW' : ∀ j, h ≤ j → j ≤ n → m ∈ W' j := fun j hj hjn => hF.mono' h j hj hjn hm1.1
  have hdim : ∀ S : Submodule K E,
      finrank K (S.map (shear φ m hφm t : E →ₗ[K] E)) = finrank K S :=
    fun S => LinearEquiv.finrank_map_eq (shear φ m hφm t) S
  have hmem : ∀ (S : Submodule K E) (u : E), u ∈ S → shear φ m hφm t u ∈ S.map (shear φ m hφm t : E →ₗ[K] E) :=
    fun S u hu => ⟨u, hu, rfl⟩
  have hmem2 : ∀ (S : Submodule K E) (u : E), u ∈ S → m ∈ S → u ∈ S.map (shear φ m hφm t : E →ₗ[K] E) :=
    fun S u hu hmS => ⟨u - (t * φ u) • m, S.sub_mem hu (S.smul_mem _ hmS), shear_sub φ m hφm t u⟩
  have hmem3 : ∀ (S : Submodule K E) (u : E), u ∈ S → φ u = 0 → u ∈ S.map (shear φ m hφm t : E →ₗ[K] E) :=
    fun S u hu hu0 => ⟨u, hu, hfix u hu0⟩
  refine ⟨fun j => (W j).map (shear φ m hφm t : E →ₗ[K] E),
    fun j => (W' j).map (shear φ m hφm t : E →ₗ[K] E), ?_, rfl, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      rw [hdim]
      exact hF.dim j hj
    · rintro j hj _ ⟨u, hu, rfl⟩
      show shear φ m hφm t u ∈ Ef j
      by_cases hji : j ≤ i
      · rw [hfix u (hφW j hji u hu)]
        exact hF.le j hj hu
      · rw [shear_apply]
        exact (Ef j).add_mem (hF.le j hj hu) ((Ef j).smul_mem _ (hmE j (by omega)))
    · intro a b hab hb
      exact Submodule.map_mono (hF.mono a b hab hb)
    · intro j hj
      rw [hdim]
      exact hF.dim' j hj
    · intro j hj u hu
      by_cases hjh : j < h
      · exact hmem3 _ u (hF.ge j hj hu) (hφE j hjh u hu)
      · exact hmem2 _ u (hF.ge j hj hu) (hmW' j (by omega) hj)
    · intro a b hab hb
      exact Submodule.map_mono (hF.mono' a b hab hb)
    · show (W' 0).map _ = (W n).map _
      rw [hF.link]
    · rintro j hj _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      show conjx φ m t x (shear φ m hφm t u) ∈ _
      rw [conjx_shear]
      exact hmem _ _ (hF.map j hj ⟨u, hu, rfl⟩)
    · intro a b hab hb
      have h0 := hF.sch a b hab hb
      by_cases hah : h ≤ a
      · refine h0.trans (fr_mono (inf_le_inf_right _ ?_))
        intro u hu
        exact hmem2 _ u hu (hmW' a hah (hab.trans hb))
      · by_cases hbi : i + 1 ≤ b
        · refine h0.trans ?_
          rw [← hdim (W' a ⊓ Ef b)]
          apply fr_mono
          rintro _ ⟨u, hu, rfl⟩
          refine ⟨hmem _ u hu.1, ?_⟩
          show shear φ m hφm t u ∈ Ef b
          rw [shear_apply]
          exact (Ef b).add_mem hu.2 ((Ef b).smul_mem _ (hmE b hbi))
        · have h1 : W b ⊔ Ef a ≤ (W' a).map (shear φ m hφm t : E →ₗ[K] E) ⊓ Ef b := by
            apply sup_le
            · intro u hu
              refine ⟨hmem3 _ u ?_ (hφW b (by omega) u hu), hF.le b hb hu⟩
              apply hF.mono' 0 a (Nat.zero_le _) (hab.trans hb)
              rw [hF.link]
              exact hF.mono b n hb le_rfl hu
            · intro u hu
              exact ⟨hmem3 _ u (hF.ge a (hab.trans hb) hu) (hφE a (by omega) u hu), hE.mono hab hu⟩
          have h2 := fr_mono h1
          have h3 := sup_inf (W b) (Ef a)
          have h4 : W b ⊓ Ef a ≤ W a :=
            (inf_le_inf_right _ (hF.mono b n hb le_rfl)).trans (hgood a (by omega))
          have h5 := fr_mono h4
          have h6 := hF.dim a (hab.trans hb)
          have h7 := hF.dim b hb
          have h8 := hE.dim a (hab.trans hb)
          have h9 := hr.add a (hab.trans hb)
          show r b + c a ≤ finrank K ((W' a).map (shear φ m hφm t : E →ₗ[K] E) ⊓ Ef b : Submodule K E)
          omega
  · rintro a ha _ ⟨⟨u, hu, rfl⟩, h2⟩
    have h3 : φ (shear φ m hφm t u) = 0 := hφE a ha _ h2
    have h4 : φ u = 0 := by
      rw [shear_apply] at h3
      simpa [hφm] using h3
    have h5 : shear φ m hφm t u = u := hfix u h4
    have h6 : u ∈ Ef a := by
      rw [← h5]
      exact h2
    exact hmem _ u (hgood a ha ⟨hu, h6⟩)
  · rintro _ ⟨⟨u, hu, rfl⟩, h2⟩
    have h4 : φ u = 0 := hφW i le_rfl u hu
    have h5 : shear φ m hφm t u = u := hfix u h4
    have h6 : u ∈ Ef h := by
      rw [← h5]
      exact h2
    exact hmem _ u (hi ⟨hu, h6⟩)
  · apply Submodule.finrank_lt_finrank_of_lt
    have key : ∀ u ∈ (W (i + 1)).map (shear φ m hφm t : E →ₗ[K] E) ⊓ Ef h,
        u ∈ W (i + 1) ⊓ Ef h ∧ φ u = 0 := by
      rintro _ ⟨⟨u, hu, rfl⟩, h2⟩
      have h3 : shear φ m hφm t u ∈ Ef h := h2
      have h4 : φ u = 0 := by
        by_contra hne
        apply hm2
        have h5 : (t * φ u) • m = shear φ m hφm t u - u := by
          rw [shear_apply]
          abel
        have h6 : (t * φ u) • m ∈ W (i + 1) ⊔ Ef h := by
          rw [h5]
          exact Submodule.sub_mem _ (Submodule.mem_sup_right h3) (Submodule.mem_sup_left hu)
        exact (Submodule.smul_mem_iff _ (mul_ne_zero ht hne)).mp h6
      have h5 : shear φ m hφm t u = u := hfix u h4
      show shear φ m hφm t u ∈ W (i + 1) ⊓ Ef h ∧ φ (shear φ m hφm t u) = 0
      rw [h5] at h3 ⊢
      exact ⟨⟨hu, h3⟩, h4⟩
    refine lt_of_le_of_ne (fun u hu => (key u hu).1) (fun heq => hφv ?_)
    have : v ∈ (W (i + 1)).map (shear φ m hφm t : E →ₗ[K] E) ⊓ Ef h := by
      show v ∈ (fun j => (W j).map (shear φ m hφm t : E →ₗ[K] E)) (i + 1) ⊓ Ef h
      rw [heq]
      exact hv
    exact (key v this).2

/-- Every point with such a flag is obtained from points in general position by limits along lines. -/
theorem FF_good {r c : ℕ → ℕ} {n : ℕ} (hr : Num r c n) {Ef : ℕ → Submodule K E} (hE : Flag Ef n)
    (Good : Submodule K E → (E →ₗ[K] E) → Prop)
    (hbase : ∀ x W W', FF r c n Ef x W W' → (∀ a ≤ n, W n ⊓ Ef a ≤ W a) → Good (W n) x)
    (hcurve : ∀ V x φ m, (∀ t : K, t ≠ 0 →
      Good (V.map (LinearMap.id + t • φ.smulRight m)) (conjx φ m t x)) → Good V x) :
    ∀ x W W', FF r c n Ef x W W' → Good (W n) x := by
  have main : ∀ k ≤ n + 1, ∀ x W W', FF r c n Ef x W W' →
      (∀ a < n + 1 - k, W n ⊓ Ef a ≤ W a) → Good (W n) x := by
    intro k
    induction k with
    | zero =>
      intro _ x W W' hF h
      exact hbase x W W' hF (fun a ha => h a (by omega))
    | succ k ih =>
      intro hk
      obtain ⟨h, hh⟩ : ∃ h, h = n + 1 - (k + 1) := ⟨_, rfl⟩
      have inner : ∀ l ≤ n - h, ∀ x W W', FF r c n Ef x W W' →
          (∀ a < h, W n ⊓ Ef a ≤ W a) → W (n - l) ⊓ Ef h ≤ W h → Good (W n) x := by
        intro l
        induction l with
        | zero =>
          intro _ x W W' hF h1 h2
          refine ih (by omega) x W W' hF (fun a ha => ?_)
          by_cases hah : a < h
          · exact h1 a hah
          · have : a = h := by omega
            subst this
            exact h2
        | succ l ihl =>
          intro hl x W W' hF h1 h2
          obtain ⟨i, hi⟩ : ∃ i, i = n - (l + 1) := ⟨_, rfl⟩
          have hi1 : n - l = i + 1 := by omega
          rw [← hi] at h2
          rw [hi1] at ihl
          have last : ∀ N : ℕ, ∀ x W W', FF r c n Ef x W W' →
              (∀ a < h, W n ⊓ Ef a ≤ W a) → W i ⊓ Ef h ≤ W h →
              finrank K (W (i + 1) ⊓ Ef h : Submodule K E) ≤ N → Good (W n) x := by
            intro N
            induction N with
            | zero =>
              intro x W W' hF h1 h2 h3
              refine ihl (by omega) x W W' hF h1 ?_
              rw [fr_bot_of (Nat.le_zero.mp h3)]
              exact bot_le
            | succ N ihN =>
              intro x W W' hF h1 h2 h3
              by_cases hb : W (i + 1) ⊓ Ef h ≤ W h
              · exact ihl (by omega) x W W' hF h1 hb
              · obtain ⟨φ, m, _, hmv⟩ := move hr hE hF (h := h) (i := i) (by omega) (by omega) h1 h2 hb
                refine hcurve (W n) x φ m (fun t ht => ?_)
                obtain ⟨U, U', hU, hUn, hU1, hU2, hU3⟩ := hmv t ht
                rw [← hUn]
                exact ihN _ U U' hU hU1 hU2 (by omega)
          exact last _ x W W' hF h1 h2 le_rfl
      intro x W W' hF h1
      rw [← hh] at h1
      refine inner (n - h) le_rfl x W W' hF h1 ?_
      have : n - (n - h) = h := by omega
      rw [this]
      exact inf_le_left
  intro x W W' hF
  exact main (n + 1) le_rfl x W W' hF (fun a ha => by omega)

end Move

end C2aux

namespace C2aux

open Module OMA.S_arxiv_1805_12297_c2

/-! ### Rank conditions are closed -/

section Minors

variable {K : Type*} [Field K]

theorem exists_li {W ι : Type*} [AddCommGroup W] [Module K W] [Finite ι] (v : ι → W) (k : ℕ)
    (h : k ≤ finrank K (Submodule.span K (Set.range v))) :
    ∃ e : Fin k → ι, LinearIndependent K (v ∘ e) := by
  obtain ⟨κ, a, ha, hs, hli⟩ := exists_linearIndependent' K v
  haveI : Finite κ := Finite.of_injective a ha
  haveI := Fintype.ofFinite κ
  have h1 : finrank K (Submodule.span K (Set.range (v ∘ a))) = Fintype.card κ := finrank_span_eq_card hli
  rw [hs] at h1
  rw [h1] at h
  obtain ⟨f⟩ : Nonempty (Fin k ↪ κ) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨a ∘ f, hli.comp f f.injective⟩

theorem exists_minor {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n K) (k : ℕ) (h : k ≤ M.rank) :
    ∃ (e : Fin k → m) (g : Fin k → n), (M.submatrix e g).det ≠ 0 := by
  rw [Matrix.rank_eq_finrank_span_cols] at h
  obtain ⟨g, hg⟩ := exists_li M.col k h
  have h1 : (M.submatrix id g).rank = k := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have h2 := finrank_span_eq_card hg
    rw [Fintype.card_fin] at h2
    exact h2
  have h2 := h1.ge
  rw [Matrix.rank_eq_finrank_span_row] at h2
  obtain ⟨e, he⟩ := exists_li _ k h2
  refine ⟨e, g, ?_⟩
  have h3 : LinearIndependent K (M.submatrix e g).row := he
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at h3
  exact h3.ne_zero

theorem rank_closed {σ m n : Type*} [Fintype m] [Fintype n] (P : Matrix m n (MvPolynomial σ K))
    (S : Set (σ → K)) (q : σ → K)
    (hq : ∀ f : MvPolynomial σ K, (∀ p ∈ S, MvPolynomial.eval p f = 0) → MvPolynomial.eval q f = 0) (k : ℕ)
    (hS : ∀ p ∈ S, (P.map (MvPolynomial.eval p)).rank ≤ k) :
    (P.map (MvPolynomial.eval q)).rank ≤ k := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e, g, h⟩ := exists_minor _ (k + 1) hcon
  have hev : ∀ p : σ → K, ((P.map (MvPolynomial.eval p)).submatrix e g).det =
      MvPolynomial.eval p (P.submatrix e g).det := by
    intro p
    rw [RingHom.map_det]
    rfl
  apply h
  rw [hev]
  apply hq
  intro p hp
  rw [← hev]
  by_contra hne
  have h1 := Matrix.rank_of_det_ne_zero hne
  have h2 := Matrix.rank_submatrix_le (P.map (MvPolynomial.eval p)) e g
  have h3 := hS p hp
  rw [Fintype.card_fin] at h1
  omega

end Minors

/-! ### Coordinates -/

section Coord

variable {K : Type*} [Field K] {n d : ℕ}

/-- The projection which forgets the coordinates of index less than `a`. -/
def pr (K : Type*) [Field K] (n a : ℕ) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun v := fun i => if a ≤ i.val then v i else 0
  map_add' u v := by
    ext i
    by_cases h : a ≤ i.val <;> simp [h]
  map_smul' s v := by
    ext i
    by_cases h : a ≤ i.val <;> simp [h]

/-- The projection onto the first `j` coordinates. -/
def qr (K : Type*) [Field K] (n j : ℕ) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun v := fun i => if i.val < j then v i else 0
  map_add' u v := by
    ext i
    by_cases h : i.val < j <;> simp [h]
  map_smul' s v := by
    ext i
    by_cases h : i.val < j <;> simp [h]

theorem ker_pr (a : ℕ) : LinearMap.ker (pr K n a) = coordFlag K n a := by
  ext v
  constructor
  · intro h i hi
    have h1 := congrFun (LinearMap.mem_ker.mp h) i
    simpa [pr, hi] using h1
  · intro h
    rw [LinearMap.mem_ker]
    ext i
    by_cases hi : a ≤ i.val
    · simpa [pr, hi] using h i hi
    · simp [pr, hi]

theorem range_qr (j : ℕ) : LinearMap.range (qr K n j) = coordFlag K n j := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩ i hi
    have : ¬ i.val < j := by omega
    simp [qr, this]
  · intro h
    refine ⟨v, ?_⟩
    ext i
    by_cases hi : i.val < j
    · simp [qr, hi]
    · simpa [qr, hi] using (h i (by omega)).symm

theorem flag_coord : Flag (coordFlag K n) n := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij v hv a ha
    exact hv a (hij.trans ha)
  · intro j hj
    let ι : (Fin j → K) →ₗ[K] (Fin n → K) :=
      { toFun := fun v i => if h : i.val < j then v ⟨i.val, h⟩ else 0
        map_add' := by
          intro u v
          ext i
          by_cases h : i.val < j <;> simp [h]
        map_smul' := by
          intro s v
          ext i
          by_cases h : i.val < j <;> simp [h] }
    have h1 : Function.Injective ι := by
      intro u v huv
      ext i
      have h2 := congrFun huv ⟨i.val, by omega⟩
      simpa [ι] using h2
    have h2 : LinearMap.range ι = coordFlag K n j := by
      ext v
      constructor
      · rintro ⟨u, rfl⟩ i hi
        have : ¬ i.val < j := by omega
        simp [ι, this]
      · intro h
        refine ⟨fun i => v ⟨i.val, by omega⟩, ?_⟩
        ext i
        by_cases hi : i.val < j
        · simp [ι, hi]
        · simpa [ι, hi] using (h i (by omega)).symm
    rw [← h2, LinearMap.finrank_range_of_inj h1, finrank_fin_fun]
  · rw [eq_top_iff]
    intro v _ a ha
    omega

/-- The block of `y` with rows from `a` on and with the first `j` columns. -/
def blk {R : Type*} [Zero R] (a j : ℕ) (y : Matrix (Fin n) (Fin n) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => if a ≤ i.val ∧ k.val < j then y i k else 0

/-- The rows of `A` from `a` on. -/
def rws {R : Type*} [Zero R] (a : ℕ) (A : Matrix (Fin n) (Fin d) R) : Matrix (Fin n) (Fin d) R :=
  Matrix.of fun i k => if a ≤ i.val then A i k else 0

theorem rank_blk (a j : ℕ) (y : Matrix (Fin n) (Fin n) K) :
    (blk a j y).rank + finrank K (coordFlag K n a ⊓ (coordFlag K n j).map y.mulVecLin : Submodule K (Fin n → K)) =
      finrank K ((coordFlag K n j).map y.mulVecLin) := by
  have h1 : (blk a j y).mulVecLin = pr K n a ∘ₗ y.mulVecLin ∘ₗ qr K n j := by
    apply LinearMap.ext
    intro v
    ext i
    show ∑ k, blk a j y i k * v k = if a ≤ i.val then ∑ k, y i k * (if k.val < j then v k else 0) else 0
    by_cases hi : a ≤ i.val
    · rw [if_pos hi]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hk : k.val < j <;> simp [blk, hi, hk]
    · rw [if_neg hi]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      simp [blk, hi]
  have h2 := rn (pr K n a) ((coordFlag K n j).map y.mulVecLin)
  rw [ker_pr, inf_comm] at h2
  rw [Matrix.rank, h1, LinearMap.range_comp, LinearMap.range_comp, range_qr]
  exact h2

theorem rank_rws (a : ℕ) (A : Matrix (Fin n) (Fin d) K) :
    (rws a A).rank + finrank K (LinearMap.range A.mulVecLin ⊓ coordFlag K n a : Submodule K (Fin n → K)) =
      finrank K (LinearMap.range A.mulVecLin) := by
  have h1 : (rws a A).mulVecLin = pr K n a ∘ₗ A.mulVecLin := by
    apply LinearMap.ext
    intro v
    ext i
    show ∑ k, rws a A i k * v k = if a ≤ i.val then ∑ k, A i k * v k else 0
    by_cases hi : a ≤ i.val
    · rw [if_pos hi]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp [rws, hi]
    · rw [if_neg hi]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      simp [rws, hi]
  have h2 := rn (pr K n a) (LinearMap.range A.mulVecLin)
  rw [ker_pr] at h2
  rw [Matrix.rank, h1, LinearMap.range_comp]
  exact h2

/-- The point of the affine space given by a pair of matrices. -/
def pt (A : Matrix (Fin n) (Fin d) K) (y : Matrix (Fin n) (Fin n) K) :
    (Fin n × Fin d) ⊕ (Fin n × Fin n) → K :=
  Sum.elim (fun s => A s.1 s.2) (fun s => y s.1 s.2)

theorem exists_frame {V : Submodule K (Fin n → K)} (hV : finrank K V = d) :
    ∃ A : Matrix (Fin n) (Fin d) K, LinearMap.range A.mulVecLin = V := by
  let b := finBasisOfFinrankEq K V hV
  refine ⟨Matrix.of fun i k => (b k : Fin n → K) i, ?_⟩
  rw [Matrix.range_mulVecLin]
  have h1 : (Matrix.of fun i k => (b k : Fin n → K) i).col = V.subtype ∘ b := by
    ext k i
    rfl
  rw [h1, Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

end Coord

/-! ### The numbers of a permutation -/

section Numbers

variable {n : ℕ}

theorem rankNumber_zero (w : Equiv.Perm (Fin n)) (d : ℕ) : rankNumber w d 0 = 0 := by
  simp [rankNumber]

theorem rankNumber_succ (w : Equiv.Perm (Fin n)) (d j : ℕ) (hj : j < n) :
    rankNumber w d (j + 1) = rankNumber w d j ∨ rankNumber w d (j + 1) = rankNumber w d j + 1 := by
  have hk : ∀ k : Fin n, (w k).val = j ↔ k = w.symm ⟨j, hj⟩ := by
    intro k
    rw [Equiv.eq_symm_apply, Fin.ext_iff]
  by_cases h : (w.symm ⟨j, hj⟩).val < d
  · right
    unfold rankNumber
    have h1 : Finset.univ.filter (fun k : Fin n => k.val < d ∧ (w k).val < j + 1) =
        insert (w.symm ⟨j, hj⟩) (Finset.univ.filter (fun k : Fin n => k.val < d ∧ (w k).val < j)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, ← hk]
      constructor
      · rintro ⟨h1, h2⟩
        omega
      · rintro (h1 | ⟨h1, h2⟩)
        · have h2 := (hk k).mp h1
          subst h2
          exact ⟨h, by omega⟩
        · exact ⟨h1, by omega⟩
    rw [h1, Finset.card_insert_of_notMem]
    simp
  · left
    unfold rankNumber
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra h3
      have h4 := (hk k).mp (by omega)
      subst h4
      exact h h1
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩

theorem rankNumber_top (w : Equiv.Perm (Fin n)) {d : ℕ} (hd : d ≤ n) : rankNumber w d n = d := by
  have h1 : Finset.univ.filter (fun k : Fin n => k.val < d ∧ (w k).val < n) =
      (Finset.univ : Finset (Fin d)).map (Fin.castLEEmb hd) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨h1, _⟩
      exact ⟨⟨k.val, h1⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.isLt, (w _).isLt⟩
  unfold rankNumber
  rw [h1, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem num_perm (w : Equiv.Perm (Fin n)) (d : ℕ) :
    Num (rankNumber w d) (fun j => j - rankNumber w d j) n := by
  have hle : ∀ j ≤ n, rankNumber w d j ≤ j := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [rankNumber_zero]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rcases rankNumber_succ w d j hj with h | h <;> omega
  refine ⟨rankNumber_zero w d, ?_, ?_⟩
  · intro j hj
    have := hle j hj
    show rankNumber w d j + (j - rankNumber w d j) = j
    omega
  · intro j hj
    have h1 := hle j hj.le
    show (_ ∧ j + 1 - rankNumber w d (j + 1) = j - rankNumber w d j + 1) ∨
      (_ ∧ j + 1 - rankNumber w d (j + 1) = j - rankNumber w d j)
    rcases rankNumber_succ w d j hj with h | h <;> omega

end Numbers

end C2aux

namespace C2aux

open Module OMA.S_arxiv_1805_12297_c2

/-! ### The rank conditions on the conormal bundle of the cell -/

section Necessary

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E] [FiniteDimensional K E]

theorem rc_of_cell {r c : ℕ → ℕ} {n : ℕ} (hr : Num r c n) {Ef : ℕ → Submodule K E} (hE : Flag Ef n)
    {x : E →ₗ[K] E} {V : Submodule K E} (hV : ∀ j ≤ n, finrank K (V ⊓ Ef j : Submodule K E) = r j)
    (hx : ∀ j ≤ n, (Ef j).map x ≤ V ⊓ Ef j) (hker : V ≤ LinearMap.ker x)
    {a i j : ℕ} (hai : a ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    finrank K ((Ef j).map x) + c i + r a ≤
      finrank K (Ef a ⊓ (Ef j).map x : Submodule K E) + c j + r i := by
  have h1 := rn x (Ef j)
  have h2 := rn x (Ef i ⊔ V ⊓ Ef j)
  have h3 : (Ef i ⊔ V ⊓ Ef j).map x = (Ef i).map x := by
    rw [Submodule.map_sup]
    have h4 : (V ⊓ Ef j).map x = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨u, hu, rfl⟩
      exact hker hu.1
    rw [h4, sup_bot_eq]
  have h4 : (Ef i ⊔ V ⊓ Ef j) ⊓ LinearMap.ker x ≤ Ef j ⊓ LinearMap.ker x :=
    inf_le_inf_right _ (sup_le (hE.mono hij) inf_le_right)
  have h5 := fr_mono h4
  have h6 := sup_inf (Ef i) (V ⊓ Ef j)
  have h7 : Ef i ⊓ (V ⊓ Ef j) = V ⊓ Ef i := by
    apply le_antisymm
    · exact le_inf (inf_le_right.trans inf_le_left) inf_le_left
    · exact le_inf inf_le_right (inf_le_inf_left V (hE.mono hij))
  rw [h7, hV i (by omega), hV j hj, hE.dim i (by omega)] at h6
  rw [h3] at h2
  have h8 := sup_inf ((Ef i).map x) (V ⊓ Ef a)
  have h9 : (Ef i).map x ⊔ V ⊓ Ef a ≤ V ⊓ Ef i :=
    sup_le (hx i (by omega)) (inf_le_inf_left V (hE.mono hai))
  have h10 := fr_mono h9
  rw [hV i (by omega)] at h10
  rw [hV a (by omega)] at h8
  have h11 : (Ef i).map x ⊓ (V ⊓ Ef a) ≤ Ef a ⊓ (Ef j).map x :=
    le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans (Submodule.map_mono (hE.mono hij)))
  have h12 := fr_mono h11
  have h13 := hE.dim j hj
  have h14 := hr.add i (by omega)
  have h15 := hr.add j hj
  omega

end Necessary

section Final

variable {K : Type*} [Field K] {n d : ℕ}

theorem upper_of_trace {y : Matrix (Fin n) (Fin n) K}
    (h : ∀ b : Matrix (Fin n) (Fin n) K, b.BlockTriangular id → Matrix.trace (y * b) = 0)
    (i k : Fin n) (hki : k ≤ i) : y i k = 0 := by
  have h1 := h (Matrix.single k i 1) (by
    intro p q hpq
    rw [Matrix.single_apply]
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact absurd hpq (not_lt.mpr hki))
  rw [Matrix.trace_mul_single] at h1
  simpa using h1

theorem trace_of_upper {y : Matrix (Fin n) (Fin n) K} (h : ∀ i k : Fin n, k ≤ i → y i k = 0)
    (b : Matrix (Fin n) (Fin n) K) (hb : b.BlockTriangular id) : Matrix.trace (y * b) = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  by_cases hk : k ≤ i
  · rw [h i k hk, zero_mul]
  · rw [hb (show id i < id k from not_le.mp hk), mul_zero]

theorem map_coord_of_upper {y : Matrix (Fin n) (Fin n) K} (h : ∀ i k : Fin n, k ≤ i → y i k = 0) (j : ℕ) :
    (coordFlag K n j).map y.mulVecLin ≤ coordFlag K n j := by
  rintro _ ⟨v, hv, rfl⟩ a ha
  show ∑ k, y a k * v k = 0
  refine Finset.sum_eq_zero (fun k _ => ?_)
  by_cases hk : k ≤ a
  · rw [h a k hk, zero_mul]
  · have : j ≤ k.val := by
      have := Fin.lt_def.mp (not_le.mp hk)
      omega
    rw [hv k this, mul_zero]

/-- `(V, x)` is in the closure of `S`, apart from the condition to be a point of the cotangent bundle. -/
def Good (d : ℕ) (S : Set (Submodule K (Fin n → K) × Matrix (Fin n) (Fin n) K)) (V : Submodule K (Fin n → K))
    (x : (Fin n → K) →ₗ[K] (Fin n → K)) : Prop :=
  ∀ A : Matrix (Fin n) (Fin d) K, LinearMap.range A.mulVecLin = V →
    ∀ f : MvPolynomial ((Fin n × Fin d) ⊕ (Fin n × Fin n)) K,
      (∀ (B : Matrix (Fin n) (Fin d) K) (y : Matrix (Fin n) (Fin n) K),
        (LinearMap.range B.mulVecLin, y) ∈ S → MvPolynomial.eval (pt B y) f = 0) →
      MvPolynomial.eval (pt A (LinearMap.toMatrix' x)) f = 0

theorem eval_aeval_poly {σ : Type*} (g : σ → Polynomial K) (t : K) (f : MvPolynomial σ K) :
    Polynomial.eval t (MvPolynomial.aeval g f) = MvPolynomial.eval (fun s => Polynomial.eval t (g s)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p s hp => simp [hp]

theorem good_curve [Infinite K] (S : Set (Submodule K (Fin n → K) × Matrix (Fin n) (Fin n) K))
    (V : Submodule K (Fin n → K)) (x : (Fin n → K) →ₗ[K] (Fin n → K)) (φ : (Fin n → K) →ₗ[K] K)
    (m : Fin n → K)
    (h : ∀ t : K, t ≠ 0 → Good d S (V.map (LinearMap.id + t • φ.smulRight m)) (conjx φ m t x)) :
    Good d S V x := by
  intro A hA f hf
  obtain ⟨N, hN⟩ : ∃ N, N = LinearMap.toMatrix' (φ.smulRight m) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X, X = LinearMap.toMatrix' x := ⟨_, rfl⟩
  let g : (Fin n × Fin d) ⊕ (Fin n × Fin n) → Polynomial K :=
    Sum.elim (fun s => Polynomial.C (A s.1 s.2) + Polynomial.X * Polynomial.C ((N * A) s.1 s.2))
      (fun s => Polynomial.C (X s.1 s.2) + Polynomial.X * Polynomial.C ((N * X - X * N) s.1 s.2)
        - Polynomial.X ^ 2 * Polynomial.C ((N * X * N) s.1 s.2))
  have hg : ∀ t : K, (fun s => Polynomial.eval t (g s)) =
      pt (A + t • (N * A)) (X + t • (N * X - X * N) - t ^ 2 • (N * X * N)) := by
    intro t
    funext s
    rcases s with s | s
    · simp only [g, pt, Sum.elim_inl, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    · simp only [g, pt, Sum.elim_inr, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
  have hzero : ∀ t : K, t ≠ 0 → Polynomial.eval t (MvPolynomial.aeval g f) = 0 := by
    intro t ht
    rw [eval_aeval_poly, hg t]
    have h1 : LinearMap.range (A + t • (N * A)).mulVecLin = V.map (LinearMap.id + t • φ.smulRight m) := by
      have h2 : (A + t • (N * A)).mulVecLin = (LinearMap.id + t • φ.smulRight m) ∘ₗ A.mulVecLin := by
        apply LinearMap.ext
        intro v
        show (A + t • (N * A)).mulVec v = A.mulVec v + t • (φ.smulRight m) (A.mulVec v)
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hN, LinearMap.toMatrix'_mulVec]
      rw [h2, LinearMap.range_comp, hA]
    have h3 : LinearMap.toMatrix' (conjx φ m t x) = X + t • (N * X - X * N) - t ^ 2 • (N * X * N) := by
      have h4 : LinearMap.toMatrix' (conjx φ m t x) = (1 + t • N) * (X * (1 - t • N)) := by
        rw [conjx, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, map_add, map_sub, map_smul,
          LinearMap.toMatrix'_id, ← hN, ← hX]
      rw [h4]
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, smul_sub, pow_two, Matrix.mul_assoc]
      module
    rw [← h3]
    exact h t ht _ h1 f hf
  have hF : MvPolynomial.aeval g f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (Set.finite_singleton (0 : K)).infinite_compl.mono (fun t ht => ?_)
    exact hzero t ht
  have h5 := eval_aeval_poly g 0 f
  rw [hF, hg 0] at h5
  rw [← hX]
  simpa using h5.symm

theorem rank_closure {p q : Type*} [Fintype p] [Fintype q]
    (P : Matrix p q (MvPolynomial ((Fin n × Fin d) ⊕ (Fin n × Fin n)) K))
    {S : Set (Submodule K (Fin n → K) × Matrix (Fin n) (Fin n) K)} {V : Submodule K (Fin n → K)}
    {x : Matrix (Fin n) (Fin n) K} (h : (V, x) ∈ zariskiClosure K n d S)
    {A : Matrix (Fin n) (Fin d) K} (hA : LinearMap.range A.mulVecLin = V) (k : ℕ)
    (hS : ∀ (B : Matrix (Fin n) (Fin d) K) (y : Matrix (Fin n) (Fin n) K),
      (LinearMap.range B.mulVecLin, y) ∈ S → (P.map (MvPolynomial.eval (pt B y))).rank ≤ k) :
    (P.map (MvPolynomial.eval (pt A x))).rank ≤ k := by
  apply rank_closed P {s | ∃ B y, (LinearMap.range B.mulVecLin, y) ∈ S ∧ s = pt B y}
  · intro f hf
    exact h.2 A hA f (fun B y hBy => hf _ ⟨B, y, hBy, rfl⟩)
  · rintro _ ⟨B, y, hBy, rfl⟩
    exact hS B y hBy

theorem schubert_of_closure (w : Equiv.Perm (Fin n)) {V : Submodule K (Fin n → K)}
    {x : Matrix (Fin n) (Fin n) K} (h : (V, x) ∈ conormalVariety K d w) : V ∈ schubertVariety K d w := by
  have hV : finrank K V = d := h.1.1
  obtain ⟨A, hA⟩ := exists_frame hV
  refine ⟨hV, fun j hj => ?_⟩
  have hmap : ∀ (B : Matrix (Fin n) (Fin d) K) (y : Matrix (Fin n) (Fin n) K),
      (rws j (Matrix.of fun i k => (MvPolynomial.X (Sum.inl (i, k)) :
        MvPolynomial ((Fin n × Fin d) ⊕ (Fin n × Fin n)) K))).map (MvPolynomial.eval (pt B y)) = rws j B := by
    intro B y
    ext i k
    by_cases hi : j ≤ i.val <;> simp [rws, pt, hi]
  have h1 := rank_closure (rws j (Matrix.of fun i k => MvPolynomial.X (Sum.inl (i, k)))) h hA
    (d - rankNumber w d j) (by
      intro B y hBy
      rw [hmap]
      have h2 := rank_rws j B
      have h3 : finrank K (LinearMap.range B.mulVecLin) = d := hBy.1.1
      have h4 := hBy.2.1.2 j hj
      have h5 : finrank K (LinearMap.range B.mulVecLin ⊓ coordFlag K n j : Submodule K (Fin n → K)) =
        rankNumber w d j := h4
      omega)
  rw [hmap] at h1
  have h2 := rank_rws j A
  rw [hA, hV] at h2
  have h3 : rankNumber w d j ≤ d := by
    unfold rankNumber
    calc _ ≤ (Finset.univ.filter (fun k : Fin n => k.val < d)).card :=
          Finset.card_le_card (fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            exact hk.1)
      _ ≤ (Finset.range d).card := by
          refine Finset.card_le_card_of_injOn (fun k : Fin n => k.val) ?_ ?_
          · intro k hk
            simpa using hk
          · intro a _ b _ hab
            exact Fin.ext hab
      _ = d := Finset.card_range d
  omega

theorem rc_of_closure (w : Equiv.Perm (Fin n)) {V : Submodule K (Fin n → K)}
    {x : Matrix (Fin n) (Fin n) K} (h : (V, x) ∈ conormalVariety K d w) {a i j : ℕ} (hai : a ≤ i)
    (hij : i ≤ j) (hj : j ≤ n) :
    finrank K ((coordFlag K n j).map x.mulVecLin) + (i - rankNumber w d i) + rankNumber w d a ≤
      finrank K (coordFlag K n a ⊓ (coordFlag K n j).map x.mulVecLin : Submodule K (Fin n → K)) +
        (j - rankNumber w d j) + rankNumber w d i := by
  have hV : finrank K V = d := h.1.1
  obtain ⟨A, hA⟩ := exists_frame hV
  have hr := num_perm w d
  have hmap : ∀ (B : Matrix (Fin n) (Fin d) K) (y : Matrix (Fin n) (Fin n) K),
      (blk a j (Matrix.of fun i k => (MvPolynomial.X (Sum.inr (i, k)) :
        MvPolynomial ((Fin n × Fin d) ⊕ (Fin n × Fin n)) K))).map (MvPolynomial.eval (pt B y)) =
        blk a j y := by
    intro B y
    ext i k
    by_cases hi : a ≤ i.val ∧ k.val < j
    · simp [blk, pt, hi]
    · simp only [blk, Matrix.map_apply, Matrix.of_apply, if_neg hi, map_zero]
  have hc := hr.monoC hij hj
  have hra := hr.monoR hai (hij.trans hj)
  have hc' : i - rankNumber w d i ≤ j - rankNumber w d j := hc
  have h1 := rank_closure (blk a j (Matrix.of fun i k => MvPolynomial.X (Sum.inr (i, k)))) h hA
    ((j - rankNumber w d j) - (i - rankNumber w d i) + (rankNumber w d i - rankNumber w d a)) (by
      intro B y hBy
      rw [hmap]
      have h2 := rank_blk a j y
      have hup := upper_of_trace hBy.2.2
      have h3 := rc_of_cell (x := y.mulVecLin) hr (flag_coord (K := K)) hBy.2.1.2
        (fun l _ => le_inf ((LinearMap.map_le_range).trans hBy.1.2.1) (map_coord_of_upper hup l))
        hBy.1.2.2 hai hij hj
      have h4 : finrank K ((coordFlag K n j).map y.mulVecLin) + (i - rankNumber w d i) + rankNumber w d a ≤
        finrank K (coordFlag K n a ⊓ (coordFlag K n j).map y.mulVecLin : Submodule K (Fin n → K)) +
        (j - rankNumber w d j) + rankNumber w d i := h3
      omega)
  rw [hmap] at h1
  have h2 := rank_blk a j x
  omega

theorem base_case (w : Equiv.Perm (Fin n)) (hd : d ≤ n) (x : (Fin n → K) →ₗ[K] (Fin n → K))
    (W W' : ℕ → Submodule K (Fin n → K))
    (hF : FF (rankNumber w d) (fun j => j - rankNumber w d j) n (coordFlag K n) x W W')
    (h : ∀ a ≤ n, W n ⊓ coordFlag K n a ≤ W a) :
    (W n, LinearMap.toMatrix' x) ∈ conormalBundleOfCell K d w := by
  have hr := num_perm w d
  have hE := flag_coord (K := K) (n := n)
  have htop := rankNumber_top w hd
  have hlin : (LinearMap.toMatrix' x).mulVecLin = x := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have hdim : finrank K (W n) = d := (hF.dim n le_rfl).trans htop
  have hW0 : W 0 = ⊥ := fr_bot_of ((hF.dim 0 (Nat.zero_le _)).trans (rankNumber_zero w d))
  have hW'n : W' n = ⊤ := by
    rw [eq_top_iff, ← hE.top]
    exact hF.ge n le_rfl
  refine ⟨⟨hdim, ?_, ?_⟩, ⟨hdim, ?_⟩, ?_⟩
  · show LinearMap.range (LinearMap.toMatrix' x).mulVecLin ≤ W n
    rw [hlin, LinearMap.range_eq_map, ← hW'n]
    exact hF.map n le_rfl
  · show W n ≤ LinearMap.ker (LinearMap.toMatrix' x).mulVecLin
    rw [hlin, ← hF.link]
    intro u hu
    have h1 := hF.map 0 (Nat.zero_le _) ⟨u, hu, rfl⟩
    rw [hW0] at h1
    exact h1
  · intro j hj
    have h1 : W n ⊓ coordFlag K n j = W j :=
      le_antisymm (h j hj) (le_inf (hF.mono j n hj le_rfl) (hF.le j hj))
    show finrank K (W n ⊓ coordFlag K n j : Submodule K (Fin n → K)) = _
    rw [h1]
    exact hF.dim j hj
  · apply trace_of_upper
    intro i k hki
    have hk := k.isLt
    have key : (coordFlag K n (k.val + 1)).map x ≤ coordFlag K n k.val := by
      rcases hr.step k.val hk with ⟨h1, _⟩ | ⟨_, h2⟩
      · have h3 : W k.val = W (k.val + 1) := eq_of_fr (hF.mono _ _ (Nat.le_succ _) hk) (by
          rw [hF.dim _ hk, hF.dim _ hk.le, h1])
        calc (coordFlag K n (k.val + 1)).map x ≤ (W' (k.val + 1)).map x :=
              Submodule.map_mono (hF.ge _ hk)
          _ ≤ W (k.val + 1) := hF.map _ hk
          _ = W k.val := h3.symm
          _ ≤ _ := hF.le _ hk.le
      · have h3 : W' k.val = W' (k.val + 1) := eq_of_fr (hF.mono' _ _ (Nat.le_succ _) hk) (by
          rw [hF.dim' _ hk, hF.dim' _ hk.le, h2])
        calc (coordFlag K n (k.val + 1)).map x ≤ (W' (k.val + 1)).map x :=
              Submodule.map_mono (hF.ge _ hk)
          _ = (W' k.val).map x := by rw [h3]
          _ ≤ W k.val := hF.map _ hk.le
          _ ≤ _ := hF.le _ hk.le
    have h1 : (Pi.single k 1 : Fin n → K) ∈ coordFlag K n (k.val + 1) := by
      intro a ha
      rw [Pi.single_eq_of_ne]
      intro hak
      subst hak
      omega
    have h2 := key ⟨_, h1, rfl⟩ i hki
    show LinearMap.toMatrix' x i k = 0
    rw [LinearMap.toMatrix'_apply]
    exact h2

theorem final [Infinite K] (hd : d ≤ n) (w : Equiv.Perm (Fin n)) :
    conormalVariety K d w =
      cotangentBundle K n d ∩ (Prod.fst ⁻¹' schubertVariety K d w) ∩
        (Prod.snd ⁻¹' (Prod.snd '' conormalVariety K d w)) := by
  apply Set.Subset.antisymm
  · rintro ⟨V, x⟩ h
    exact ⟨⟨h.1, schubert_of_closure w h⟩, ⟨_, h, rfl⟩⟩
  · rintro ⟨V, x⟩ ⟨⟨hcot, hV⟩, ⟨⟨V', x'⟩, h', hx'⟩⟩
    have hxx : x' = x := hx'
    subst hxx
    have hV' : V ∈ schubertVariety K d w := hV
    have hr := num_perm w d
    have hE := flag_coord (K := K) (n := n)
    have hrange : LinearMap.range x'.mulVecLin ≤ V := hcot.2.1
    have hker : V ≤ LinearMap.ker x'.mulVecLin := hcot.2.2
    have hInv : InvR (rankNumber w d) (fun j => j - rankNumber w d j) n (coordFlag K n) x'.mulVecLin n V := by
      refine ⟨hV'.1.trans (rankNumber_top w hd).symm, hV'.2, ?_⟩
      intro a i j hai _ hij hj
      have h1 := rc_of_closure w h' hai hij hj
      have h2 : V ⊓ coordFlag K n a ⊓ (coordFlag K n j).map x'.mulVecLin =
          coordFlag K n a ⊓ (coordFlag K n j).map x'.mulVecLin := by
        rw [inf_assoc]
        exact inf_eq_right.mpr (inf_le_right.trans (LinearMap.map_le_range.trans hrange))
      rw [h2]
      exact h1
    obtain ⟨W, W', hWn, hF⟩ := exists_FF hr hE hInv hker
    have hgood := FF_good hr hE (Good d (conormalBundleOfCell K d w))
      (fun x W W' hF h A hA f hf => hf A _ (by
        rw [hA]
        exact base_case w hd x W W' hF h))
      (fun V x φ m h => good_curve _ V x φ m h) _ W W' hF
    rw [hWn] at hgood
    refine ⟨hcot, fun A hA f hf => ?_⟩
    have h1 := hgood A hA f hf
    have h2 : LinearMap.toMatrix' x'.mulVecLin = x' := by
      rw [← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
    rw [h2] at h1
    exact h1

end Final

end C2aux

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_12297_c2.main := by
  intro K _ _ n d hd w
  exact C2aux.final hd w
