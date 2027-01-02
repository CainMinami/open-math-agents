import OMAStatements.S_mo_121010
import Mathlib

/-!
First reduction for MathOverflow 121010: is there an o-minimal expansion of the real field with a
trans-exponential definable function?

H1 (Kneser 1949, J. reine angew. Math. 187, 56-67): there is a real-analytic Abel function `A` for
  `exp` with `A' > 0` on `(0, ∞)`: `A (exp x) = A x + 1` for `x > 0`.
H2 (Chernikov-Kaplan-Padgett 2026, "A transexponential o-minimal structure", arXiv:2612.33644, the
  c = 0 case of their theorem): for every such `A` some o-minimal expansion `D` of the real field
  (in the set form of the statement file) has the graph of the compositional inverse of
  `A | [1, ∞)` as a definable set: `{p : ℝ² | 1 ≤ p 1 ∧ A (p 1) = p 0} ∈ D 2`.
main: let `f x = A⁻¹(x)` for `x ≥ A 1` and `f x = 0` otherwise.  From `A (exp x) = A x + 1` one gets
  `A x ≤ x / 2` for large `x` by induction over iterates of `exp`; so `f t ≤ exp^[k] t` with
  `t ≥ 1` gives `t = A (f t) ≤ A (exp^[k] t) = A t + k`, impossible for large `t`.  The graph of `f`
  is `{p | 1 ≤ p 1 ∧ A (p 1) = p 0} ∪ ({p 0 < A 1} ∩ {p 1 = 0})`, definable in `D` from the closure
  axioms.
-/

namespace OMA.R_mo_121010_R2

open OMA.S_mo_121010 Filter

/-- Kneser's real-analytic Abel function for `exp`. -/
def H1 : Prop :=
  ∃ A : ℝ → ℝ, (∀ x : ℝ, 0 < x → AnalyticAt ℝ A x) ∧
    (∀ x : ℝ, 0 < x → 0 < deriv A x) ∧
    (∀ x : ℝ, 0 < x → A (Real.exp x) = A x + 1)

/-- Chernikov-Kaplan-Padgett: o-minimality, with the inverse of `A | [1, ∞)` definable. -/
def H2 : Prop :=
  ∀ A : ℝ → ℝ, (∀ x : ℝ, 0 < x → AnalyticAt ℝ A x) →
    (∀ x : ℝ, 0 < x → 0 < deriv A x) →
    (∀ x : ℝ, 0 < x → A (Real.exp x) = A x + 1) →
    ∃ D : ∀ n : ℕ, Set (Set (Fin n → ℝ)),
      IsExpansionOfRealField D ∧ IsOMinimal D ∧
        {p : Fin 2 → ℝ | 1 ≤ p 1 ∧ A (p 1) = p 0} ∈ D 2

/-! ### closure properties of a structure `D` in set form -/

section Def
variable {D : ∀ n : ℕ, Set (Set (Fin n → ℝ))}

lemma compl_mem (hD : IsExpansionOfRealField D) {n : ℕ} {S : Set (Fin n → ℝ)} (h : S ∈ D n) :
    Sᶜ ∈ D n := hD.2.1 n S h

lemma union_mem (hD : IsExpansionOfRealField D) {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : S ∈ D n) (hT : T ∈ D n) : S ∪ T ∈ D n := hD.2.2.1 n S hS T hT

lemma inter_mem (hD : IsExpansionOfRealField D) {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : S ∈ D n) (hT : T ∈ D n) : S ∩ T ∈ D n := by
  have heq : S ∩ T = (Sᶜ ∪ Tᶜ)ᶜ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
    tauto
  rw [heq]
  exact compl_mem hD (union_mem hD (compl_mem hD hS) (compl_mem hD hT))

lemma univ_mem (hD : IsExpansionOfRealField D) (n : ℕ) :
    (Set.univ : Set (Fin n → ℝ)) ∈ D n := hD.1 n

lemma empty_mem (hD : IsExpansionOfRealField D) (n : ℕ) :
    (∅ : Set (Fin n → ℝ)) ∈ D n := by
  have h : (Set.univ : Set (Fin n → ℝ))ᶜ ∈ D n := compl_mem hD (univ_mem hD n)
  simpa using h

lemma init_pre (hD : IsExpansionOfRealField D) {n : ℕ} {S : Set (Fin n → ℝ)} (hS : S ∈ D n) :
    {x : Fin (n + 1) → ℝ | Fin.init x ∈ S} ∈ D (n + 1) := hD.2.2.2.1 n S hS

lemma tail_pre (hD : IsExpansionOfRealField D) {n : ℕ} {S : Set (Fin n → ℝ)} (hS : S ∈ D n) :
    {x : Fin (n + 1) → ℝ | Fin.tail x ∈ S} ∈ D (n + 1) := hD.2.2.2.2.1 n S hS

lemma proj_mem (hD : IsExpansionOfRealField D) {n : ℕ} {S : Set (Fin (n + 1) → ℝ)}
    (hS : S ∈ D (n + 1)) : Fin.init '' S ∈ D n := hD.2.2.2.2.2.1 n S hS

lemma diag_mem (hD : IsExpansionOfRealField D) {n : ℕ} (i j : Fin n) :
    {x : Fin n → ℝ | x i = x j} ∈ D n := hD.2.2.2.2.2.2.1 n i j

lemma sings_mem (hD : IsExpansionOfRealField D) (r : ℝ) :
    {x : Fin 1 → ℝ | x 0 = r} ∈ D 1 := hD.2.2.2.2.2.2.2.1 r

lemma order_mem (hD : IsExpansionOfRealField D) : {x : Fin 2 → ℝ | x 0 < x 1} ∈ D 2 :=
  hD.2.2.2.2.2.2.2.2.1

/-- The coordinate `0` equal to `r`, as a subset of `ℝ²`. -/
lemma coord0_mem (hD : IsExpansionOfRealField D) (r : ℝ) :
    {p : Fin 2 → ℝ | p 0 = r} ∈ D 2 := by
  have h := init_pre hD (sings_mem hD r)
  have heq : {x : Fin 2 → ℝ | Fin.init x ∈ {t : Fin 1 → ℝ | t 0 = r}}
      = {p : Fin 2 → ℝ | p 0 = r} := by
    ext p; simp [Fin.init]
  rwa [heq] at h

/-- The coordinate `1` equal to `r`, as a subset of `ℝ²`. -/
lemma coord1_mem (hD : IsExpansionOfRealField D) (r : ℝ) :
    {p : Fin 2 → ℝ | p 1 = r} ∈ D 2 := by
  have h := tail_pre hD (sings_mem hD r)
  have heq : {x : Fin 2 → ℝ | Fin.tail x ∈ {t : Fin 1 → ℝ | t 0 = r}}
      = {p : Fin 2 → ℝ | p 1 = r} := by
    ext p; simp [Fin.tail]
  rwa [heq] at h

/-- `x 1 < x 0` is definable: it is the complement of `x 0 ≤ x 1`. -/
lemma swap_order_mem (hD : IsExpansionOfRealField D) :
    {p : Fin 2 → ℝ | p 1 < p 0} ∈ D 2 := by
  have h := union_mem hD (order_mem hD) (diag_mem hD (0 : Fin 2) 1)
  have hc := compl_mem hD h
  have heq : ({p : Fin 2 → ℝ | p 0 < p 1} ∪ {p : Fin 2 → ℝ | p 0 = p 1})ᶜ
      = {p : Fin 2 → ℝ | p 1 < p 0} := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_setOf_eq, not_or]
    constructor
    · rintro ⟨h1, h2⟩
      exact lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
    · intro h
      exact ⟨not_lt.mpr (le_of_lt h), ne_of_gt h⟩
  rwa [heq] at hc

/-- `{t : ℝ | t < r}` as a subset of `ℝ`. -/
lemma lt_const_1 (hD : IsExpansionOfRealField D) (r : ℝ) :
    {t : Fin 1 → ℝ | t 0 < r} ∈ D 1 := by
  have hA : {x : Fin 2 → ℝ | x 0 < x 1} ∩ {x : Fin 2 → ℝ | x 1 = r} ∈ D 2 :=
    inter_mem hD (order_mem hD) (coord1_mem hD r)
  have h := proj_mem hD hA
  have heq : Fin.init '' ({x : Fin 2 → ℝ | x 0 < x 1} ∩ {x : Fin 2 → ℝ | x 1 = r})
      = {t : Fin 1 → ℝ | t 0 < r} := by
    ext t
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, hxt⟩
      have h0 : x 0 = t 0 := by
        have := congrFun hxt 0
        simpa [Fin.init] using this
      show t 0 < r
      rw [← h0, ← hx2]; exact hx1
    · intro ht
      refine ⟨fun i : Fin 2 => if i = 0 then t 0 else r, ⟨?_, ?_⟩, ?_⟩
      · show (if (0 : Fin 2) = 0 then t 0 else r) < (if (1 : Fin 2) = 0 then t 0 else r)
        simpa using ht
      · show (if (1 : Fin 2) = 0 then t 0 else r) = r
        simp
      · funext i
        fin_cases i <;> simp [Fin.init]
  rwa [heq] at h

end Def

/-! ### iterates of `exp` -/

section Iter
lemma iter_exp_one_pos : ∀ n : ℕ, 1 ≤ Real.exp^[n] 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Real.one_le_exp (by linarith)

lemma iter_exp_one_ge_succ : ∀ n : ℕ, (n : ℝ) + 1 ≤ Real.exp^[n] 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := Real.add_one_le_exp (Real.exp^[n] 1)
    push_cast
    linarith

lemma two_mul_le_exp {y : ℝ} (hy : 2 ≤ y) : 2 * y ≤ Real.exp y := by
  have hy0 : 0 < y := by linarith
  have hlog : Real.log (2 * y) ≤ y := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have hl2 : Real.log 2 ≤ 0.7 := by
      have := Real.log_two_lt_d9
      linarith
    have hly : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
    linarith
  calc 2 * y = Real.exp (Real.log (2 * y)) := (Real.exp_log (by linarith)).symm
    _ ≤ Real.exp y := Real.exp_le_exp.mpr hlog

lemma iter_exp_one_ge_two_pow : ∀ n : ℕ, (2 : ℝ) ^ n ≤ Real.exp^[n] 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp only [pow_one, Function.iterate_zero, id_eq]
      have := Real.add_one_le_exp 1
      have h2 := iter_exp_one_ge_succ 1
      simp only [Nat.cast_one] at h2
      linarith
    · have hge2 : (2 : ℝ) ≤ Real.exp^[n] 1 := by
        have := iter_exp_one_ge_succ n
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
        linarith
      have h1 := two_mul_le_exp hge2
      linarith

lemma iter_exp_one_mono : Monotone (fun n : ℕ => Real.exp^[n] 1) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Function.iterate_succ_apply']
  have h := Real.add_one_le_exp (Real.exp^[n] 1)
  linarith

lemma iter_exp_ge_one_of_one_le {t : ℝ} (ht : 1 ≤ t) : ∀ k : ℕ, 1 ≤ Real.exp^[k] t := by
  intro k
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Real.one_le_exp (by linarith)

end Iter

theorem main : H1 → H2 → type_of% @OMA.S_mo_121010.main := by
  intro h1 h2
  obtain ⟨A, hAan, hAd, hAab⟩ := h1
  obtain ⟨D, hDexp, hDomi, hDinv⟩ := h2 A hAan hAd hAab
  -- continuity and strict monotonicity on (0, ∞)
  have hAcontOn : ContinuousOn A (Set.Ioi 0) :=
    continuousOn_of_forall_continuousAt (fun x hx => (hAan x hx).continuousAt)
  have hmono : StrictMonoOn A (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0) hAcontOn
      (fun x hx => hAd x (by simpa using hx))
  have hAle : ∀ x : ℝ, 1 ≤ x → A 1 ≤ A x := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hmono (Set.mem_Ioi.mpr one_pos)
        (Set.mem_Ioi.mpr (lt_trans one_pos hlt)) hlt)
  -- A is unbounded
  have hAbel_iter_one : ∀ n : ℕ, A (Real.exp^[n] 1) = A 1 + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rw [hAab (Real.exp^[n] 1) (by have := iter_exp_one_pos n; linarith)]
      rw [ih]; push_cast; ring
  have hunbdd : ∀ y : ℝ, ∃ x : ℝ, 1 ≤ x ∧ y < A x := by
    intro y
    obtain ⟨n, hn⟩ := exists_nat_gt (y - A 1)
    refine ⟨Real.exp^[n] 1, iter_exp_one_pos n, ?_⟩
    rw [hAbel_iter_one n]; linarith
  -- every t ≥ A 1 has a preimage ≥ 1
  have hsurj : ∀ t : ℝ, A 1 ≤ t → ∃ y : ℝ, 1 ≤ y ∧ A y = t := by
    intro t ht
    rcases eq_or_lt_of_le ht with heq | hlt
    · exact ⟨1, le_rfl, heq⟩
    · obtain ⟨x, hx1, hxA⟩ := hunbdd t
      have hcontIcc : ContinuousOn A (Set.Icc 1 x) :=
        hAcontOn.mono (fun z hz => lt_of_lt_of_le one_pos hz.1)
      have hmem : t ∈ Set.Icc (A 1) (A x) := ⟨ht, le_of_lt hxA⟩
      have := intermediate_value_Icc hx1 hcontIcc hmem
      obtain ⟨y, hy, hyA⟩ := this
      exact ⟨y, hy.1, hyA⟩
  have huniq : ∀ y z : ℝ, 1 ≤ y → 1 ≤ z → A y = A z → y = z := by
    intro y z hy hz h
    rcases lt_trichotomy y z with hlt | heq | hgt
    · exfalso
      exact ne_of_lt (hmono (Set.mem_Ioi.mpr (lt_of_lt_of_le one_pos hy))
        (Set.mem_Ioi.mpr (lt_of_lt_of_le one_pos hz)) hlt) h
    · exact heq
    · exfalso
      exact ne_of_gt (hmono (Set.mem_Ioi.mpr (lt_of_lt_of_le one_pos hz))
        (Set.mem_Ioi.mpr (lt_of_lt_of_le one_pos hy)) hgt) h
  -- the function f
  let f : ℝ → ℝ := fun x => if h : A 1 ≤ x then (hsurj x h).choose else 0
  have hf_ge : ∀ x (h : A 1 ≤ x), 1 ≤ f x := by
    intro x h
    simp only [f, dif_pos h]
    exact (hsurj x h).choose_spec.1
  have hf_A : ∀ x (h : A 1 ≤ x), A (f x) = x := by
    intro x h
    simp only [f, dif_pos h]
    exact (hsurj x h).choose_spec.2
  have hf_zero : ∀ x, ¬ (A 1 ≤ x) → f x = 0 := by
    intro x h
    simp only [f, dif_neg h]
  -- eventual bound A x ≤ x / 2
  have hbound : ∀ᶠ t : ℝ in atTop, A t ≤ t / 2 := by
    have hcontIcc : ContinuousOn A (Set.Icc (1:ℝ) (Real.exp 1)) :=
      hAcontOn.mono (fun z hz => lt_of_lt_of_le one_pos hz.1)
    have hne : (Set.Icc (1:ℝ) (Real.exp 1)).Nonempty :=
      ⟨1, le_rfl, Real.one_le_exp (by norm_num)⟩
    obtain ⟨x0, _hx0mem, hx0max⟩ := isCompact_Icc.exists_isMaxOn hne hcontIcc
    set M : ℝ := A x0 with hMdef
    have hM : ∀ x : ℝ, 1 ≤ x → x ≤ Real.exp 1 → A x ≤ M := fun x h1 h2 => hx0max ⟨h1, h2⟩
    have hiter : ∀ n : ℕ, ∀ x : ℝ, 1 ≤ x → x ≤ Real.exp^[n+1] 1 → A x ≤ M + n := by
      intro n
      induction n with
      | zero =>
        intro x h1 h2
        have := hM x h1 (by simpa using h2)
        simpa using this
      | succ n ih =>
        intro x h1 h2
        by_cases hle : x ≤ Real.exp^[n+1] 1
        · have := ih x h1 hle
          push_cast; linarith
        · push_neg at hle
          have hx1 : 1 < x := lt_of_le_of_lt (iter_exp_one_pos (n+1)) hle
          have hlog_pos : 0 < Real.log x := Real.log_pos hx1
          have hstep : A x = A (Real.log x) + 1 := by
            have h := hAab (Real.log x) hlog_pos
            rwa [Real.exp_log (by linarith)] at h
          have hlog_ge1 : 1 ≤ Real.log x := by
            have hE : Real.exp 1 ≤ Real.exp^[n+1] 1 := by
              rw [Function.iterate_succ_apply']
              exact Real.exp_le_exp.mpr (iter_exp_one_pos n)
            have hxge : Real.exp 1 ≤ x := le_trans hE (le_of_lt hle)
            have := Real.log_le_log (Real.exp_pos 1) hxge
            rwa [Real.log_exp] at this
          have hlog_le : Real.log x ≤ Real.exp^[n+1] 1 := by
            have hxle : x ≤ Real.exp (Real.exp^[n+1] 1) := by
              rw [← Function.iterate_succ_apply' (f := Real.exp) (n + 1) (1:ℝ)]
              exact h2
            calc Real.log x ≤ Real.log (Real.exp (Real.exp^[n+1] 1)) :=
                  Real.log_le_log (by linarith) hxle
              _ = Real.exp^[n+1] 1 := Real.log_exp _
          have := ih (Real.log x) hlog_ge1 hlog_le
          rw [hstep]; push_cast; linarith
    obtain ⟨N, hN⟩ := exists_nat_ge M
    have hpow : ∀ n : ℕ, N + 3 ≤ n → 2 * (M + n) ≤ (2:ℝ)^n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have h2N : (N : ℝ) + 1 ≤ (2:ℝ)^N := by
          have := Nat.lt_two_pow_self (n := N)
          have h' : N + 1 ≤ 2 ^ N := this
          exact_mod_cast h'
        have hpow3 : (2:ℝ)^(N+3) = 8 * (2:ℝ)^N := by rw [pow_add]; ring
        rw [hpow3]; push_cast at hN ⊢; nlinarith
      | succ n hn ih =>
        have hpow' : (2:ℝ)^(n+1) = 2 * (2:ℝ)^n := by rw [pow_succ']
        have hn3 : (3 : ℝ) ≤ n := by
          have : 3 ≤ n := by omega
          exact_mod_cast this
        have h2n : (2:ℝ)^n ≥ 2 := by
          calc (2:ℝ)^n ≥ 2 ^ 3 := by
                apply pow_le_pow_right₀ (by norm_num); exact_mod_cast hn3
            _ = 8 := by norm_num
          linarith
        rw [hpow']; push_cast at ih ⊢; linarith
    have hex : ∀ x : ℝ, ∃ n : ℕ, x ≤ Real.exp^[n+1] 1 := by
      intro x
      obtain ⟨n, hn⟩ := exists_nat_ge x
      refine ⟨n, ?_⟩
      have h := iter_exp_one_ge_succ (n+1)
      push_cast at h
      linarith
    refine Filter.eventually_atTop.mpr ⟨max (Real.exp^[N+3] 1) 1 + 1, fun t ht => ?_⟩
    have htlt : max (Real.exp^[N+3] 1) 1 < t := by linarith [ht]
    have ht1 : 1 ≤ t := le_of_lt (lt_of_le_of_lt (le_max_right _ _) htlt)
    have htE : Real.exp^[N+3] 1 < t := lt_of_le_of_lt (le_max_left _ _) htlt
    have hspec : t ≤ Real.exp^[Nat.find (hex t)+1] 1 := Nat.find_spec (hex t)
    have hmin : ∀ m < Nat.find (hex t), ¬ (t ≤ Real.exp^[m+1] 1) :=
      fun m hm => Nat.find_min (hex t) hm
    have hn_ge : N + 3 ≤ Nat.find (hex t) := by
      by_contra hlt
      push_neg at hlt
      have h1 : Real.exp^[Nat.find (hex t)+1] 1 ≤ Real.exp^[N+3] 1 :=
        iter_exp_one_mono (by omega)
      linarith [hspec]
    have hAt : A t ≤ M + Nat.find (hex t) :=
      hiter _ t ht1 (by simpa using hspec)
    have hpos : 0 < Nat.find (hex t) := by omega
    have hEn : Real.exp^[Nat.find (hex t)] 1 < t := by
      have h1 := hmin (Nat.find (hex t) - 1) (by omega)
      have h2 : Real.exp^[(Nat.find (hex t) - 1)+1] 1 = Real.exp^[Nat.find (hex t)] 1 := by
        congr 1; omega
      rw [h2] at h1
      exact not_le.mp h1
    have hp := hpow (Nat.find (hex t)) hn_ge
    have h2p := iter_exp_one_ge_two_pow (Nat.find (hex t))
    push_cast at hp hAt ⊢
    linarith
  -- domination
  have hAbel_iter : ∀ k : ℕ, ∀ t : ℝ, 1 ≤ t → A (Real.exp^[k] t) = A t + k := by
    intro k
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      rw [Function.iterate_succ_apply']
      rw [hAab (Real.exp^[k] t) (by have := iter_exp_ge_one_of_one_le ht k; linarith)]
      rw [ih t ht]; push_cast; ring
  have hdom : ∀ k : ℕ, ∀ᶠ t in atTop, Real.exp^[k] t < f t := by
    intro k
    filter_upwards [hbound,
      Filter.eventually_ge_atTop (max (max (A 1) 1) (2 * (k:ℝ) + 2))] with t hb ht
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) ht)
    have hA1t : A 1 ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) ht)
    have htk : 2 * (k:ℝ) + 2 ≤ t := le_trans (le_max_right _ _) ht
    by_contra hcon
    push_neg at hcon
    have hft : 1 ≤ f t := hf_ge t hA1t
    have hmono2 : A (f t) ≤ A (Real.exp^[k] t) := by
      rcases lt_or_eq_of_le hcon with hlt | heq
      · exact le_of_lt (hmono (Set.mem_Ioi.mpr (lt_of_lt_of_le one_pos hft))
          (Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one (iter_exp_ge_one_of_one_le ht1 k)))
          (by linarith))
      · rw [heq]
    have hge : t ≤ A t + k := by
      calc t = A (f t) := (hf_A t hA1t).symm
        _ ≤ A (Real.exp^[k] t) := hmono2
        _ = A t + k := hAbel_iter k t ht1
    linarith
  -- the graph of f is definable
  have hA1set : {p : Fin 2 → ℝ | p 0 < A 1} ∈ D 2 := by
    have h := lt_const_1 hDexp (A 1)
    have h2 := init_pre hDexp h
    have heq : {x : Fin 2 → ℝ | Fin.init x ∈ {t : Fin 1 → ℝ | t 0 < A 1}}
        = {p : Fin 2 → ℝ | p 0 < A 1} := by
      ext p; simp [Fin.init]
    rwa [heq] at h2
  have hzero1 : {p : Fin 2 → ℝ | p 1 = (0:ℝ)} ∈ D 2 := coord1_mem hDexp 0
  have hS : ({p : Fin 2 → ℝ | p 0 < A 1} ∩ {p : Fin 2 → ℝ | p 1 = (0:ℝ)}) ∈ D 2 :=
    inter_mem hDexp hA1set hzero1
  have hgraph : {p : Fin 2 → ℝ | f (p 0) = p 1} ∈ D 2 := by
    have heq : {p : Fin 2 → ℝ | f (p 0) = p 1}
        = {p : Fin 2 → ℝ | 1 ≤ p 1 ∧ A (p 1) = p 0} ∪
          ({p : Fin 2 → ℝ | p 0 < A 1} ∩ {p : Fin 2 → ℝ | p 1 = (0:ℝ)}) := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff]
      constructor
      · intro hp
        rcases lt_or_ge (p 0) (A 1) with hlt | hge
        · exact Or.inr ⟨hlt, by rw [← hp]; exact hf_zero (p 0) (not_le.mpr hlt)⟩
        · exact Or.inl ⟨by rw [← hp]; exact hf_ge (p 0) hge,
            by rw [← hp]; exact hf_A (p 0) hge⟩
      · rintro (⟨h1, h2⟩ | ⟨hlt, hz⟩)
        · have hge : A 1 ≤ p 0 := by rw [← h2]; exact hAle (p 1) h1
          have h1' := hf_A (p 0) hge
          exact huniq (f (p 0)) (p 1) (hf_ge (p 0) hge) h1 (by rw [h1', h2])
        · rw [hz]; exact hf_zero (p 0) (not_le.mpr hlt)
    rw [heq]
    exact union_mem hDexp hDinv hS
  exact ⟨D, f, hDexp, hDomi, hgraph, hdom⟩

end OMA.R_mo_121010_R2
