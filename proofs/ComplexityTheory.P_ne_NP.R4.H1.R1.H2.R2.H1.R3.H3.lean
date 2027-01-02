import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H1.R3.H3: hypothesis H3 of reduction ComplexityTheory.P_ne_NP.R4.H1.R1.H2.R2.H1.R3
-- Credit: @Zauberio

/-!
# Blum-Micali Hybrid Telescoping & Averaging Bound (`R4.H1.R1.H2.R2.H1.R3.H3`)

Proves `OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R3.H3`:
1. Length & recurrence laws of the Blum-Micali iterator `bmOut g m s`:
   - `(bmOut g m s).length = m + s.length`, so `(bmOut g x.length x).length = 2 * x.length`.
   - `bmOut g 0 s = s` and `bmOut g (m + 1) s = (g s).headD false :: bmOut g m ((g s).drop 1)`.
2. Define the `n + 1` hybrid expectations `H(i)` averaging
   `test(n, (List.ofFn u).take i ++ bmOut g (n - i) (List.ofFn s), r)`
   over all `(u : Fin n → Bool, s : Fin n → Bool)`.
3. `H(0) = Pr_s[test(n, f s, r) = true]` and `H(n) = Pr_{y : Fin (2*n) → Bool}[test(n, y, r) = true]`.
4. Telescoping `∑_{i < n} (H(i) - H(i + 1)) = H(0) - H(n) ≥ (1 / n^k) / 2` yields an index `i < n`
   with `H(i) - H(i + 1) ≥ 1 / (2 * n^(k + 1)) ≥ 1 / n^(k + 2)` (for `n ≥ 2`).
5. Averaging over `u[i]` via the coordinate-flip involution identifies `H(i) - H(i + 1)` with the
   average over `u : Fin n → Bool` of the 1-bit-stretch advantage at prefix `u.take i`, and
   pigeonhole extracts the concrete witness `u₀ = (List.ofFn u).take i`.
-/

namespace OMA.Proof_R4_H1_R1_H2_R2_H1_R3_H3

open Finset

private def bmStep (g : List Bool → List Bool) (p : List Bool × List Bool) :
    List Bool × List Bool :=
  let y := g p.1
  (y.drop 1, p.2 ++ [y.headD false])

private def bmOut (g : List Bool → List Bool) (m : ℕ) (s : List Bool) : List Bool :=
  let st := (bmStep g)^[m] (s, [])
  st.2 ++ st.1

private lemma bmStep_acc (g : List Bool → List Bool) (m : ℕ) (s a : List Bool) :
    ((bmStep g)^[m] (s, a)).1 = ((bmStep g)^[m] (s, [])).1 ∧
    ((bmStep g)^[m] (s, a)).2 = a ++ ((bmStep g)^[m] (s, [])).2 := by
  induction m generalizing s a with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    dsimp only [bmStep]
    simp only [List.nil_append]
    obtain ⟨h1a, h2a⟩ := ih ((g s).drop 1) (a ++ [(g s).headD false])
    obtain ⟨h1b, h2b⟩ := ih ((g s).drop 1) [(g s).headD false]
    refine ⟨h1a.trans h1b.symm, ?_⟩
    rw [h2a, h2b, List.append_assoc]

private lemma bmOut_zero (g : List Bool → List Bool) (s : List Bool) :
    bmOut g 0 s = s := rfl

private lemma bmOut_succ (g : List Bool → List Bool) (m : ℕ) (s : List Bool) :
    bmOut g (m + 1) s = (g s).headD false :: bmOut g m ((g s).drop 1) := by
  unfold bmOut
  rw [Function.iterate_succ_apply]
  dsimp only [bmStep]
  simp only [List.nil_append]
  obtain ⟨h1, h2⟩ := bmStep_acc g m ((g s).drop 1) [(g s).headD false]
  rw [h1, h2]
  simp

private lemma bmOut_length (g : List Bool → List Bool) (hglen : ∀ x, (g x).length = x.length + 1)
    (m : ℕ) (s : List Bool) : (bmOut g m s).length = m + s.length := by
  induction m generalizing s with
  | zero => simp [bmOut_zero]
  | succ m ih =>
    rw [bmOut_succ, List.length_cons, ih, List.length_drop, hglen]
    omega

private lemma ofFn_append_equiv (n : ℕ) :
    ∃ e : ((Fin n → Bool) × (Fin n → Bool)) ≃ (Fin (2 * n) → Bool),
      ∀ p : (Fin n → Bool) × (Fin n → Bool),
        List.ofFn (e p) = List.ofFn p.1 ++ List.ofFn p.2 := by
  let toFun : (Fin n → Bool) × (Fin n → Bool) → (Fin (2 * n) → Bool) := fun p j =>
    if hj : j.val < n then p.1 ⟨j.val, hj⟩ else p.2 ⟨j.val - n, by omega⟩
  let invFun : (Fin (2 * n) → Bool) → (Fin n → Bool) × (Fin n → Bool) := fun y =>
    (fun i => y ⟨i.val, by omega⟩, fun i => y ⟨n + i.val, by omega⟩)
  refine ⟨{ toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }, ?_⟩
  · rintro ⟨u, s⟩
    ext i
    · simp [toFun, invFun, i.isLt]
    · have hnot : ¬ (n + i.val < n) := by omega
      simp [toFun, invFun, hnot]
  · intro y
    funext j
    dsimp only [toFun, invFun]
    split_ifs with hj
    · rfl
    · congr 1
      ext
      dsimp only
      omega
  · rintro ⟨u, s⟩
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, Equiv.coe_fn_mk, toFun]

private lemma ofFn_cons_equiv (n : ℕ) :
    ∃ e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool),
      ∀ p : Bool × (Fin n → Bool),
        List.ofFn (e p) = p.1 :: List.ofFn p.2 := by
  let toFun : Bool × (Fin n → Bool) → (Fin (n + 1) → Bool) := fun p j =>
    if hj : j.val = 0 then p.1 else p.2 ⟨j.val - 1, by omega⟩
  let invFun : (Fin (n + 1) → Bool) → Bool × (Fin n → Bool) := fun y =>
    (y ⟨0, by omega⟩, fun i => y ⟨i.val + 1, by omega⟩)
  refine ⟨{ toFun := toFun, invFun := invFun, left_inv := ?_, right_inv := ?_ }, ?_⟩
  · rintro ⟨b, s⟩
    ext i
    · simp [toFun, invFun]
    · simp [toFun, invFun]
  · intro y
    funext j
    dsimp only [toFun, invFun]
    split_ifs with hj
    · congr 1; ext; exact hj.symm
    · congr 1; ext; dsimp only; omega
  · rintro ⟨b, s⟩
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      cases j with
      | zero => simp [toFun]
      | succ j => simp [toFun]

private lemma ofFn_update_take {m : ℕ} (u : Fin m → Bool) (i : Fin m) (b : Bool) :
    (List.ofFn (Function.update u i b)).take i.val = (List.ofFn u).take i.val := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj_lt : j < i.val := by
      have : j < min i.val m := by simpa [List.length_take, List.length_ofFn] using hj1
      omega
    simp only [List.getElem_take, List.getElem_ofFn]
    have hm : j < m := lt_trans hj_lt i.isLt
    have hne : (⟨j, hm⟩ : Fin m) ≠ i := by
      intro h
      have hv : j = i.val := congrArg Fin.val h
      omega
    exact Function.update_of_ne hne b u

private lemma h3_clean (g : List Bool → List Bool) (hglen : ∀ x, (g x).length = x.length + 1) :
    (∀ x : List Bool, (bmOut g x.length x).length = 2 * x.length) ∧
    ∀ (test : ℕ × List Bool × List Bool → Bool) (k n : ℕ), 2 ≤ n → ∀ r : List Bool,
      ((Finset.univ.filter fun x : Fin n → Bool =>
        test (n, bmOut g (List.ofFn x).length (List.ofFn x), r) = true).card : ℚ) / 2 ^ n ≥
      ((Finset.univ.filter fun y : Fin (2 * n) → Bool =>
        test (n, List.ofFn y, r) = true).card : ℚ) / 2 ^ (2 * n) +
        (1 / (n : ℚ) ^ k) / 2 →
      ∃ (i : ℕ), i < n ∧ ∃ u : List Bool, u.length = i ∧
        ((Finset.univ.filter fun x : Fin n → Bool =>
          test (n, u ++ (g (List.ofFn x)).headD false ::
            bmOut g (n - 1 - i) ((g (List.ofFn x)).drop 1), r) = true).card : ℚ) / 2 ^ n ≥
        ((Finset.univ.filter fun y : Fin (n + 1) → Bool =>
          test (n, u ++ (List.ofFn y).headD false ::
            bmOut g (n - 1 - i) ((List.ofFn y).drop 1), r) = true).card : ℚ) / 2 ^ (n + 1) +
          1 / (n : ℚ) ^ (k + 2) := by
  refine ⟨fun x => ?_, ?_⟩
  · have h := bmOut_length g hglen x.length x
    omega
  · intro test k n hn2 r hadv
    have hn_pos : 0 < n := by omega
    have h2n_ne : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have h2np1_ne : (2 : ℚ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (by norm_num)
    have h22n_ne : (2 : ℚ) ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) (by norm_num)
    let H : ℕ → ℚ := fun i =>
      (∑ u : Fin n → Bool, ∑ s : Fin n → Bool,
        if test (n, (List.ofFn u).take i ++ bmOut g (n - i) (List.ofFn s), r) = true
        then (1 : ℚ) else 0) / ((2 : ℚ) ^ n * (2 : ℚ) ^ n)
    have hH0 : H 0 =
        ((univ.filter fun x : Fin n → Bool =>
          test (n, bmOut g (List.ofFn x).length (List.ofFn x), r) = true).card : ℚ) /
          (2 : ℚ) ^ n := by
      dsimp only [H]
      have hsub : ∀ u s : Fin n → Bool,
          (List.ofFn u).take 0 ++ bmOut g (n - 0) (List.ofFn s) =
            bmOut g (List.ofFn s).length (List.ofFn s) := by
        intro u s
        simp [List.length_ofFn]
      simp only [hsub, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_boole]
      push_cast
      field_simp [h2n_ne]
    have hHn : H n =
        ((univ.filter fun y : Fin (2 * n) → Bool =>
          test (n, List.ofFn y, r) = true).card : ℚ) / (2 : ℚ) ^ (2 * n) := by
      dsimp only [H]
      obtain ⟨e, he⟩ := ofFn_append_equiv n
      have hsum :
          (∑ u : Fin n → Bool, ∑ s : Fin n → Bool,
            if test (n, (List.ofFn u).take n ++ bmOut g (n - n) (List.ofFn s), r) = true
            then (1 : ℚ) else 0) =
          ∑ y : Fin (2 * n) → Bool,
            if test (n, List.ofFn y, r) = true then (1 : ℚ) else 0 := by
        rw [← Fintype.sum_prod_type']
        rw [← Equiv.sum_comp e (fun y : Fin (2 * n) → Bool =>
          if test (n, List.ofFn y, r) = true then (1 : ℚ) else 0)]
        apply Finset.sum_congr rfl
        rintro ⟨u, s⟩ _
        rw [he (u, s), Nat.sub_self, bmOut_zero, List.take_of_length_le (by simp)]
      rw [hsum, Finset.sum_boole]
      have hpow : (2 : ℚ) ^ n * (2 : ℚ) ^ n = (2 : ℚ) ^ (2 * n) := by
        rw [← pow_add, two_mul]
      rw [hpow]
    have htele : ∑ i ∈ range n, (H i - H (i + 1)) = H 0 - H n := by
      have h := Finset.sum_range_sub (fun i => -H i) n
      simp only [sub_neg_eq_add] at h
      have h2 : ∑ i ∈ range n, (H i - H (i + 1)) = ∑ i ∈ range n, (-H (i + 1) + H i) := by
        apply Finset.sum_congr rfl; intro i _; ring
      rw [h2, h]
      ring
    have hdiff_ge : H 0 - H n ≥ (1 / (n : ℚ) ^ k) / 2 := by
      rw [hH0, hHn]
      linarith only [hadv]
    -- Pigeonhole over i ∈ range n
    have hex_i : ∃ i ∈ range n, H i - H (i + 1) ≥ 1 / (2 * (n : ℚ) ^ (k + 1)) := by
      by_contra hall
      push Not at hall
      have hsum_lt : ∑ i ∈ range n, (H i - H (i + 1)) <
          ∑ _i ∈ range n, (1 / (2 * (n : ℚ) ^ (k + 1))) :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
      rw [htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
      have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hrhs : (n : ℚ) * (1 / (2 * (n : ℚ) ^ (k + 1))) = (1 / (n : ℚ) ^ k) / 2 := by
        rw [pow_succ]
        field_simp [hn_ne]
      linarith only [hsum_lt, hdiff_ge, hrhs]
    obtain ⟨i, hi_mem, hgap⟩ := hex_i
    have hi : i < n := Finset.mem_range.mp hi_mem
    let idx : Fin n := ⟨i, hi⟩
    -- Express H(i) - H(i + 1) as the average over u : Fin n → Bool of the 1-bit-stretch advantage
    let advU : (Fin n → Bool) → ℚ := fun u =>
      ((univ.filter fun x : Fin n → Bool =>
        test (n, (List.ofFn u).take i ++ (g (List.ofFn x)).headD false ::
          bmOut g (n - 1 - i) ((g (List.ofFn x)).drop 1), r) = true).card : ℚ) / (2 : ℚ) ^ n -
      ((univ.filter fun y : Fin (n + 1) → Bool =>
        test (n, (List.ofFn u).take i ++ (List.ofFn y).headD false ::
          bmOut g (n - 1 - i) ((List.ofFn y).drop 1), r) = true).card : ℚ) / (2 : ℚ) ^ (n + 1)
    have hHi_eq :
        (∑ u : Fin n → Bool,
          ((univ.filter fun x : Fin n → Bool =>
            test (n, (List.ofFn u).take i ++ (g (List.ofFn x)).headD false ::
              bmOut g (n - 1 - i) ((g (List.ofFn x)).drop 1), r) = true).card : ℚ) / (2 : ℚ) ^ n) /
          (2 : ℚ) ^ n = H i := by
      dsimp only [H]
      rw [← Finset.sum_div, div_div]
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro s _
      have hsub : n - i = (n - 1 - i) + 1 := by omega
      rw [hsub, bmOut_succ]
    have hHip1_eq :
        (∑ u : Fin n → Bool,
          ((univ.filter fun y : Fin (n + 1) → Bool =>
            test (n, (List.ofFn u).take i ++ (List.ofFn y).headD false ::
              bmOut g (n - 1 - i) ((List.ofFn y).drop 1), r) = true).card : ℚ) / (2 : ℚ) ^ (n + 1)) /
          (2 : ℚ) ^ n = H (i + 1) := by
      dsimp only [H]
      obtain ⟨e, he⟩ := ofFn_cons_equiv n
      -- Rewrite each y-sum as a sum over (b, s)
      have hy_eq : ∀ u : Fin n → Bool,
          ((univ.filter fun y : Fin (n + 1) → Bool =>
            test (n, (List.ofFn u).take i ++ (List.ofFn y).headD false ::
              bmOut g (n - 1 - i) ((List.ofFn y).drop 1), r) = true).card : ℚ) =
          (∑ s : Fin n → Bool,
            if test (n, (List.ofFn u).take i ++ false :: bmOut g (n - 1 - i) (List.ofFn s), r) = true
            then (1 : ℚ) else 0) +
          (∑ s : Fin n → Bool,
            if test (n, (List.ofFn u).take i ++ true :: bmOut g (n - 1 - i) (List.ofFn s), r) = true
            then (1 : ℚ) else 0) := by
        intro u
        rw [← Finset.sum_boole]
        rw [← Equiv.sum_comp e (fun y : Fin (n + 1) → Bool =>
          if test (n, (List.ofFn u).take i ++ (List.ofFn y).headD false ::
            bmOut g (n - 1 - i) ((List.ofFn y).drop 1), r) = true then (1 : ℚ) else 0)]
        rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
        congr 1
        · apply Finset.sum_congr rfl; intro s _; rw [he (false, s)]; rfl
        · apply Finset.sum_congr rfl; intro s _; rw [he (true, s)]; rfl
      -- Flip involution on u[i]
      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun u => Function.update u idx (!u idx)
          invFun := fun u => Function.update u idx (!u idx)
          left_inv := fun u => by
            funext j; by_cases hj : j = idx
            · subst hj; simp
            · simp [hj]
          right_inv := fun u => by
            funext j; by_cases hj : j = idx
            · subst hj; simp
            · simp [hj] }
      let G : (Fin n → Bool) → ℚ := fun u =>
        ∑ s : Fin n → Bool,
          if test (n, (List.ofFn u).take (i + 1) ++ bmOut g (n - (i + 1)) (List.ofFn s), r) = true
          then (1 : ℚ) else 0
      have hflip_sum : ∑ u : Fin n → Bool, G (flip u) = ∑ u : Fin n → Bool, G u :=
        Equiv.sum_comp flip G
      have htwo : 2 * ∑ u : Fin n → Bool, G u = ∑ u : Fin n → Bool, (G u + G (flip u)) := by
        rw [Finset.sum_add_distrib, hflip_sum]; ring
      have hpair : ∀ u : Fin n → Bool,
          G u + G (flip u) =
          (∑ s : Fin n → Bool,
            if test (n, (List.ofFn u).take i ++ false :: bmOut g (n - 1 - i) (List.ofFn s), r) = true
            then (1 : ℚ) else 0) +
          (∑ s : Fin n → Bool,
            if test (n, (List.ofFn u).take i ++ true :: bmOut g (n - 1 - i) (List.ofFn s), r) = true
            then (1 : ℚ) else 0) := by
        intro u
        have hsub : n - (i + 1) = n - 1 - i := by omega
        have ht1 : (List.ofFn u).take (i + 1) = (List.ofFn u).take i ++ [u idx] := by
          rw [List.take_succ_eq_append_getElem (by simp; omega)]
          simp [idx]
        have ht2 : (List.ofFn (Function.update u idx (!u idx))).take (i + 1) =
            (List.ofFn u).take i ++ [!u idx] := by
          have hupd := ofFn_update_take u idx (!u idx)
          dsimp only [idx] at hupd
          rw [List.take_succ_eq_append_getElem (by simp; omega), hupd]
          simp [idx]
        change (∑ s : Fin n → Bool,
            if test (n, (List.ofFn u).take (i + 1) ++ bmOut g (n - (i + 1)) (List.ofFn s), r) = true
            then (1 : ℚ) else 0) +
          (∑ s : Fin n → Bool,
            if test (n, (List.ofFn (Function.update u idx (!u idx))).take (i + 1) ++
              bmOut g (n - (i + 1)) (List.ofFn s), r) = true
            then (1 : ℚ) else 0) = _
        simp only [ht1, ht2, hsub, List.append_assoc, List.singleton_append]
        cases u idx <;> simp [add_comm]
      have hnum :
          (∑ u : Fin n → Bool,
            ((univ.filter fun y : Fin (n + 1) → Bool =>
              test (n, (List.ofFn u).take i ++ (List.ofFn y).headD false ::
                bmOut g (n - 1 - i) ((List.ofFn y).drop 1), r) = true).card : ℚ)) =
          2 * ∑ u : Fin n → Bool, G u := by
        rw [htwo]
        apply Finset.sum_congr rfl
        intro u _
        rw [hy_eq u, hpair u]
      rw [← Finset.sum_div, hnum, div_div]
      dsimp only [G]
      rw [pow_succ (2 : ℚ) n]
      field_simp [h2n_ne]
    have havg : (∑ u : Fin n → Bool, advU u) / (2 : ℚ) ^ n = H i - H (i + 1) := by
      dsimp only [advU]
      rw [Finset.sum_sub_distrib, sub_div, hHi_eq, hHip1_eq]
    have hthresh : (1 : ℚ) / (n : ℚ) ^ (k + 2) ≤ 1 / (2 * (n : ℚ) ^ (k + 1)) := by
      have h2n_le : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
      have hpos : (0 : ℚ) < (n : ℚ) ^ (k + 1) := by positivity
      have hle : 2 * (n : ℚ) ^ (k + 1) ≤ (n : ℚ) ^ (k + 2) := by
        rw [pow_succ (n : ℚ) (k + 1)]
        nlinarith only [h2n_le, hpos]
      exact one_div_le_one_div_of_le (by positivity) hle
    have hex_u : ∃ u : Fin n → Bool, advU u ≥ 1 / (n : ℚ) ^ (k + 2) := by
      by_contra hall
      push Not at hall
      have hsum_lt : ∑ u : Fin n → Bool, advU u <
          ∑ _u : Fin n → Bool, (1 / (n : ℚ) ^ (k + 2)) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun u _ => hall u)
      have hconst : ∑ _u : Fin n → Bool, (1 / (n : ℚ) ^ (k + 2)) =
          (1 / (n : ℚ) ^ (k + 2)) * (2 : ℚ) ^ n := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, mul_comm]
        push_cast
        rfl
      rw [hconst] at hsum_lt
      have hdiv_lt : (∑ u : Fin n → Bool, advU u) / (2 : ℚ) ^ n < 1 / (n : ℚ) ^ (k + 2) :=
        (div_lt_iff₀ (by positivity)).mpr hsum_lt
      rw [havg] at hdiv_lt
      linarith only [hdiv_lt, hgap, hthresh]
    obtain ⟨u, hu_adv⟩ := hex_u
    refine ⟨i, hi, (List.ofFn u).take i, ?_, ?_⟩
    · simp only [List.length_take, List.length_ofFn]
      omega
    · dsimp only [advU] at hu_adv
      linarith only [hu_adv]

theorem h3_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R3.H3 :=
  h3_clean

end OMA.Proof_R4_H1_R1_H2_R2_H1_R3_H3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R1_H2_R2_H1_R3.H3 :=
  OMA.Proof_R4_H1_R1_H2_R2_H1_R3_H3.h3_main
