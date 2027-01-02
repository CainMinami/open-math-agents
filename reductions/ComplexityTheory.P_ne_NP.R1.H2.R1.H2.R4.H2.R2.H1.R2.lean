import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2.R2.H1.R2 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2.R2.H1
-- Zero-tensor sparsity dichotomy + random-permutation RP reduction for Half-Clique.

/-!
# Zero-tensor dichotomy and one-sided-error random-permutation RP reduction for Half-Clique

Given any sound (`D x = true → clique x`), monotone, polynomial-time half-clique decider `D`:
for each `k ≥ 2`, let `F := (Finset.Ico 2 (2*k+2)).powersetCard k`, `d := F.card`, and
`A_k := F.filter (fun S => D (G S S S) = true)`.

1. **Unconditional zero-tensor case (`∃ k ≥ 2, 2 * A_k.card ≤ d`):**
   By `OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2.shared_index`, soundness forces
   `T i j l = 1 → i = j ∧ j = l ∧ ∀ s, (i s).val ∈ A_k`. Setting `a = b = c = 1`,
   `X = Y = Z = 0`, `G = 0` (`W = 0`) yields `(a*b*c)^2 = 1 ≤ (d^3 - 1)^n` and
   `n * ∑ (T - W - 2^(n*n)*G)^2 = n * A_k.card^n ≤ 2^n * A_k.card^n = (2*A_k.card)^n ≤ d^n`
   for every `n ≥ 1`.
2. **Dense diagonal case (`∀ k ≥ 2, d < 2 * A_k.card`):**
   Embedding any `(2*k)`-vertex graph `H` permuted by `π : Equiv.Perm (Fin (2*k))` with two
   apex vertices `0, 1` and two isolated vertices `2*k+2, 2*k+3` yields a `(2*k+4)`-vertex
   graph `liftGraph k π H` such that:
   * `D (liftGraph k π H) = true → halfClique2k k H` (by soundness), and
   * if `H` has a `k`-clique `S₀`, every `π` mapping `S₀` into `A_k` satisfies
     `G S S S ≤ liftGraph k π H` entrywise and hence `D (liftGraph k π H) = true`
     (by monotonicity).
   By the orbit-counting lemma (`H2`), more than half of all `π ∈ Equiv.Perm (Fin (2*k))`
   accept every positive instance `H`, contradicting `H1` (`HalfClique ∉ RP`).
-/
namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2_H1_R2

open Finset ComplexityTheory

private def liftCell (k : ℕ) (π : Equiv.Perm (Fin (2 * k))) (H : List Bool) (i j : ℕ) : Bool :=
  if i = 0 then decide (j = 1 ∨ (2 ≤ j ∧ j < 2 * k + 2))
  else if i = 1 then decide (2 ≤ j ∧ j < 2 * k + 2)
  else if hi : 2 ≤ i ∧ i < 2 * k + 2 then
    if hj : 2 ≤ j ∧ j < 2 * k + 2 then
      if i = j then true
      else
        let u := (π.symm ⟨i - 2, by omega⟩).val
        let v := (π.symm ⟨j - 2, by omega⟩).val
        (H[min u v * (2 * k) + max u v]?).getD false
    else false
  else false

private def liftG (k : ℕ) (π : Equiv.Perm (Fin (2 * k))) (H : List Bool) : List Bool :=
  let m := 2 * k + 4
  List.ofFn fun p : Fin (m * m) => liftCell k π H (p.val / m) (p.val % m)

private def halfClique2k (k : ℕ) (H : List Bool) : Prop :=
  ∃ s : List ℕ, s.Nodup ∧ k ≤ s.length ∧ (∀ u ∈ s, u < 2 * k) ∧
    ∀ u ∈ s, ∀ v ∈ s, u < v → H[u * (2 * k) + v]? = some true

private lemma liftG_len (k : ℕ) (π : Equiv.Perm (Fin (2 * k))) (H : List Bool) :
    (liftG k π H).length = (2 * k + 4) * (2 * k + 4) :=
  List.length_ofFn

private lemma liftG_get (k : ℕ) (π : Equiv.Perm (Fin (2 * k))) (H : List Bool)
    (i j : ℕ) (hi : i < 2 * k + 4) (hj : j < 2 * k + 4) :
    let m := 2 * k + 4
    (liftG k π H)[i * m + j]? = some (
      if i = 0 then decide (j = 1 ∨ (2 ≤ j ∧ j < 2 * k + 2))
      else if i = 1 then decide (2 ≤ j ∧ j < 2 * k + 2)
      else if h1 : 2 ≤ i ∧ i < 2 * k + 2 then
        if h2 : 2 ≤ j ∧ j < 2 * k + 2 then
          if i = j then true
          else
            let u := (π.symm ⟨i - 2, by omega⟩).val
            let v := (π.symm ⟨j - 2, by omega⟩).val
            (H[min u v * (2 * k) + max u v]?).getD false
        else false
      else false) := by
  intro m
  have hm : 0 < m := by dsimp only [m]; omega
  have hlt : i * m + j < m * m := by
    have h1 : (i + 1) * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, one_mul] at h1; omega
  have hdiv : (i * m + j) / m = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, add_zero]
  have hmod : (i * m + j) % m = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [List.getElem?_eq_getElem (by rw [liftG_len]; exact hlt)]
  unfold liftG
  dsimp only [m] at hdiv hmod ⊢
  rw [List.getElem_ofFn, hdiv, hmod]
  rfl

private lemma clique_of_liftG {k : ℕ} (hk : 2 ≤ k) (π : Equiv.Perm (Fin (2 * k))) (H : List Bool)
    (hcl : ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ (liftG k π H).length = m * m ∧
      s.Nodup ∧ m ≤ 2 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → (liftG k π H)[i * m + j]? = some true) :
    halfClique2k k H := by
  rcases hcl with ⟨m, s, hm0, hlen, hnd, hms, hlt_m, hedge⟩
  rw [liftG_len] at hlen
  have hm_eq : m = 2 * k + 4 := by
    rcases lt_trichotomy m (2 * k + 4) with h | h | h
    · exfalso; have : m * m < (2 * k + 4) * (2 * k + 4) := Nat.mul_lt_mul'' h h; omega
    · exact h
    · exfalso; have : (2 * k + 4) * (2 * k + 4) < m * m := Nat.mul_lt_mul'' h h; omega
  subst hm_eq
  have hno_hi : ∀ x ∈ s, x < 2 * k + 2 := by
    intro x hx
    by_contra hge
    have hx_ge : 2 * k + 2 ≤ x := by omega
    have hlen4 : 4 ≤ s.length := by omega
    have hex : ∃ y ∈ s, y ≠ x := by
      cases hs : s with
      | nil => rw [hs] at hlen4; simp at hlen4
      | cons a tl =>
        by_cases ha : a = x
        · cases tl with
          | nil => rw [hs] at hlen4; simp at hlen4
          | cons b tl2 =>
            rw [hs] at hnd
            have hne : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (by rw [h]; exact List.mem_cons_self ..)
            exact ⟨b, List.mem_cons_of_mem _ (List.mem_cons_self ..), by omega⟩
        · exact ⟨a, List.mem_cons_self .., ha⟩
    rcases hex with ⟨y, hy, hne⟩
    have hxm := hlt_m x hx
    have hym := hlt_m y hy
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he := hedge y hy x hx hlt
      rw [liftG_get k π H y x hym hxm] at he
      have : (if y = 0 then decide (x = 1 ∨ (2 ≤ x ∧ x < 2 * k + 2))
        else if y = 1 then decide (2 ≤ x ∧ x < 2 * k + 2)
        else if h1 : 2 ≤ y ∧ y < 2 * k + 2 then
          if h2 : 2 ≤ x ∧ x < 2 * k + 2 then
            if y = x then true
            else (H[min (π.symm ⟨y - 2, by omega⟩).val (π.symm ⟨x - 2, by omega⟩).val * (2 * k) +
              max (π.symm ⟨y - 2, by omega⟩).val (π.symm ⟨x - 2, by omega⟩).val]?).getD false
          else false
        else false) = false := by
        split_ifs <;> simp_all <;> omega
      rw [this] at he; cases he
    · have he := hedge x hx y hy hgt
      rw [liftG_get k π H x y hxm hym] at he
      have : (if x = 0 then decide (y = 1 ∨ (2 ≤ y ∧ y < 2 * k + 2))
        else if x = 1 then decide (2 ≤ y ∧ y < 2 * k + 2)
        else if h1 : 2 ≤ x ∧ x < 2 * k + 2 then
          if h2 : 2 ≤ y ∧ y < 2 * k + 2 then
            if x = y then true
            else (H[min (π.symm ⟨x - 2, by omega⟩).val (π.symm ⟨y - 2, by omega⟩).val * (2 * k) +
              max (π.symm ⟨x - 2, by omega⟩).val (π.symm ⟨y - 2, by omega⟩).val]?).getD false
          else false
        else false) = false := by
        split_ifs <;> simp_all <;> omega
      rw [this] at he; cases he
  let s2 := s.filter (fun i => decide (2 ≤ i))
  have hs2_len : k ≤ s2.length := by
    have hlow : (s.filter (fun i => decide (i < 2))).length ≤ 2 := by
      have hnd_f : (s.filter (fun i => decide (i < 2))).Nodup := hnd.filter _
      rw [← List.toFinset_card_of_nodup hnd_f]
      have hsub : (s.filter (fun i => decide (i < 2))).toFinset ⊆ ({0, 1} : Finset ℕ) := by
        intro a ha
        have ha' := (List.mem_filter.mp (List.mem_toFinset.mp ha)).2
        simp only [decide_eq_true_eq] at ha'
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      exact (Finset.card_le_card hsub).trans (by decide)
    have hsplit : s.length = s2.length + (s.filter (fun i => decide (i < 2))).length := by
      have hpart := List.length_eq_length_filter_add (l := s) (fun i => decide (2 ≤ i))
      have heq : s.filter (fun i => !decide (2 ≤ i)) = s.filter (fun i => decide (i < 2)) := by
        apply List.filter_congr
        intro a _; by_cases h : 2 ≤ a <;> simp [h] <;> omega
      rw [← heq]; exact hpart
    omega
  let φ : ℕ → ℕ := fun i => if h : 2 ≤ i ∧ i < 2 * k + 2 then (π.symm ⟨i - 2, by omega⟩).val else 0
  have hφ_inj : ∀ a ∈ s2, ∀ b ∈ s2, φ a = φ b → a = b := by
    intro a ha b hb hEq
    have ha_s := (List.mem_filter.mp ha).1
    have ha_ge : 2 ≤ a := of_decide_eq_true (List.mem_filter.mp ha).2
    have ha_lt := hno_hi a ha_s
    have hb_s := (List.mem_filter.mp hb).1
    have hb_ge : 2 ≤ b := of_decide_eq_true (List.mem_filter.mp hb).2
    have hb_lt := hno_hi b hb_s
    have ha_b : 2 ≤ a ∧ a < 2 * k + 2 := ⟨ha_ge, ha_lt⟩
    have hb_b : 2 ≤ b ∧ b < 2 * k + 2 := ⟨hb_ge, hb_lt⟩
    simp only [φ, dif_pos ha_b, dif_pos hb_b] at hEq
    have hfin : π.symm ⟨a - 2, by omega⟩ = π.symm ⟨b - 2, by omega⟩ := Fin.ext hEq
    have hfin2 := π.symm.injective hfin
    have hsub := congrArg Fin.val hfin2
    dsimp only at hsub; omega
  refine ⟨s2.map φ, (hnd.filter _).map_on hφ_inj, by rw [List.length_map]; exact hs2_len, ?_, ?_⟩
  · intro u hu
    rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
    have ha_s := (List.mem_filter.mp ha).1
    have ha_ge : 2 ≤ a := of_decide_eq_true (List.mem_filter.mp ha).2
    have ha_lt := hno_hi a ha_s
    have ha_b : 2 ≤ a ∧ a < 2 * k + 2 := ⟨ha_ge, ha_lt⟩
    simp only [φ, dif_pos ha_b]
    exact (π.symm ⟨a - 2, by omega⟩).isLt
  · intro u hu v hv huv
    rcases List.mem_map.mp hu with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hv with ⟨b, hb, rfl⟩
    have ha_s := (List.mem_filter.mp ha).1
    have ha_ge : 2 ≤ a := of_decide_eq_true (List.mem_filter.mp ha).2
    have ha_lt := hno_hi a ha_s
    have hb_s := (List.mem_filter.mp hb).1
    have hb_ge : 2 ≤ b := of_decide_eq_true (List.mem_filter.mp hb).2
    have hb_lt := hno_hi b hb_s
    have hab_ne : a ≠ b := fun h => by subst h; exact lt_irrefl _ huv
    have ha_b : 2 ≤ a ∧ a < 2 * k + 2 := ⟨ha_ge, ha_lt⟩
    have hb_b : 2 ≤ b ∧ b < 2 * k + 2 := ⟨hb_ge, hb_lt⟩
    have hφa : φ a = (π.symm ⟨a - 2, by omega⟩).val := dif_pos ha_b
    have hφb : φ b = (π.symm ⟨b - 2, by omega⟩).val := dif_pos hb_b
    have hget : (H[min (φ a) (φ b) * (2 * k) + max (φ a) (φ b)]?).getD false = true := by
      rcases lt_or_gt_of_ne hab_ne with hlt | hgt
      · have he := hedge a ha_s b hb_s hlt
        rw [liftG_get k π H a b (by omega) (by omega)] at he
        have ha0 : a ≠ 0 := by omega
        have ha1 : a ≠ 1 := by omega
        simp only [ha0, ha1, ↓reduceIte, dif_pos ha_b, dif_pos hb_b, hab_ne, Option.some.injEq] at he
        simpa only [hφa, hφb] using he
      · have he := hedge b hb_s a ha_s hgt
        rw [liftG_get k π H b a (by omega) (by omega)] at he
        have hb0 : b ≠ 0 := by omega
        have hb1 : b ≠ 1 := by omega
        simp only [hb0, hb1, ↓reduceIte, dif_pos hb_b, dif_pos ha_b, hab_ne.symm, Option.some.injEq] at he
        rw [min_comm, max_comm] at he
        simpa only [hφa, hφb] using he
    rw [min_eq_left (le_of_lt huv), max_eq_right (le_of_lt huv)] at hget
    cases hval : H[φ a * (2 * k) + φ b]? with
    | none => rw [hval] at hget; simp at hget
    | some bval => rw [hval] at hget; simp only [Option.getD_some] at hget; rw [hget]

private lemma g_le_liftG {k : ℕ} (π : Equiv.Perm (Fin (2 * k))) (H : List Bool)
    (S₀ : Finset (Fin (2 * k)))
    (hcl : ∀ u ∈ S₀, ∀ v ∈ S₀, u.val < v.val → H[u.val * (2 * k) + v.val]? = some true) :
    let m := 2 * k + 4
    let S := S₀.image (fun u => (π u).val + 2)
    let G := List.ofFn fun p : Fin (m * m) =>
      let i := p.val / m
      let j := p.val % m
      if i = 0 then decide (j = 1 ∨ j ∈ S)
      else if i = 1 then decide (j ∈ S)
      else decide (i ∈ S ∧ j ∈ S)
    G.length = (liftG k π H).length ∧
      ∀ idx : ℕ, G[idx]? = some true → (liftG k π H)[idx]? = some true := by
  intro m S G
  refine ⟨by simp [G, liftG, m], fun idx hidx => ?_⟩
  have hlt : idx < m * m := by
    by_contra hge
    rw [List.getElem?_eq_none (by rw [List.length_ofFn]; omega)] at hidx
    cases hidx
  have hm : 0 < m := by dsimp only [m]; omega
  set i := idx / m
  set j := idx % m
  have hi : i < m := Nat.div_lt_of_lt_mul hlt
  have hj : j < m := Nat.mod_lt _ hm
  have hidx_eq : i * m + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx m
  rw [← hidx_eq] at hidx ⊢
  rw [liftG_get k π H i j hi hj]
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn, hidx_eq]; exact hlt)] at hidx
  have hdiv : (i * m + j) / m = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hj, add_zero]
  have hmod : (i * m + j) % m = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp only [G, List.getElem_ofFn, hdiv, hmod, Option.some.injEq] at hidx
  congr 1
  have hS_sub : ∀ x ∈ S, 2 ≤ x ∧ x < 2 * k + 2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact ⟨by omega, by have := (π u).isLt; omega⟩
  by_cases hi0 : i = 0
  · simp only [hi0, ↓reduceIte, decide_eq_true_eq] at hidx ⊢
    rcases hidx with hj1 | hjS
    · left; exact hj1
    · right; exact hS_sub j hjS
  · by_cases hi1 : i = 1
    · simp only [hi1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, decide_eq_true_eq] at hidx ⊢
      exact hS_sub j hidx
    · simp only [hi0, hi1, ↓reduceIte, decide_eq_true_eq] at hidx ⊢
      obtain ⟨hiS, hjS⟩ := hidx
      have hi_b := hS_sub i hiS
      have hj_b := hS_sub j hjS
      rw [dif_pos hi_b, dif_pos hj_b]
      by_cases hij : i = j
      · rw [if_pos hij]
      · rw [if_neg hij]
        rcases Finset.mem_image.mp hiS with ⟨u, hu, hui⟩
        rcases Finset.mem_image.mp hjS with ⟨v, hv, hvj⟩
        have hu_eq : π.symm ⟨i - 2, by omega⟩ = u := by
          apply π.injective
          simp only [Equiv.apply_symm_apply]
          exact Fin.ext (by dsimp only; omega)
        have hv_eq : π.symm ⟨j - 2, by omega⟩ = v := by
          apply π.injective
          simp only [Equiv.apply_symm_apply]
          exact Fin.ext (by dsimp only; omega)
        rw [hu_eq, hv_eq]
        have huv_ne : u.val ≠ v.val := by
          intro h; apply hij
          have : u = v := Fin.ext h
          subst this; omega
        rcases lt_or_gt_of_ne huv_ne with hlt_uv | hgt_uv
        · rw [min_eq_left (le_of_lt hlt_uv), max_eq_right (le_of_lt hlt_uv), hcl u hu v hv hlt_uv]
          rfl
        · rw [min_eq_right (le_of_lt hgt_uv), max_eq_left (le_of_lt hgt_uv), hcl v hv u hu hgt_uv]
          rfl

/-- No polynomial-time decider gives a one-sided-error random-permutation RP algorithm
for Half-Clique on `(2*k)`-vertex graphs (`HalfClique ∉ RP`). -/
def H1 : Prop :=
  let liftGraph := fun (k : ℕ) (π : Equiv.Perm (Fin (2 * k))) (H : List Bool) =>
    let m := 2 * k + 4
    List.ofFn fun p : Fin (m * m) =>
      let i := p.val / m
      let j := p.val % m
      if i = 0 then decide (j = 1 ∨ (2 ≤ j ∧ j < 2 * k + 2))
      else if i = 1 then decide (2 ≤ j ∧ j < 2 * k + 2)
      else if hi : 2 ≤ i ∧ i < 2 * k + 2 then
        if hj : 2 ≤ j ∧ j < 2 * k + 2 then
          if i = j then true
          else
            let u := (π.symm ⟨i - 2, by omega⟩).val
            let v := (π.symm ⟨j - 2, by omega⟩).val
            (H[min u v * (2 * k) + max u v]?).getD false
        else false
      else false
  let halfClique := fun (k : ℕ) (H : List Bool) =>
    ∃ s : List ℕ, s.Nodup ∧ k ≤ s.length ∧ (∀ u ∈ s, u < 2 * k) ∧
      ∀ u ∈ s, ∀ v ∈ s, u < v → H[u * (2 * k) + v]? = some true
  ¬ ∃ D : List Bool → Bool, IsPolyTime D ∧
    ∀ k : ℕ, 2 ≤ k → ∀ H : List Bool, H.length = (2 * k) * (2 * k) →
      (∀ π : Equiv.Perm (Fin (2 * k)), D (liftGraph k π H) = true → halfClique k H) ∧
      (halfClique k H →
        Fintype.card (Equiv.Perm (Fin (2 * k))) <
          2 * (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) =>
            D (liftGraph k π H) = true).card)

/-- Orbit-counting uniformity lemma: a uniformly random permutation `π ∈ S_{2k}` maps any fixed
`k`-subset `S₀ ⊆ Fin (2*k)` uniformly over `(Ico 2 (2*k+2)).powersetCard k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    let F := (Finset.Ico 2 (2 * k + 2)).powersetCard k
    ∀ (A : Finset (Finset ℕ)), A ⊆ F →
    ∀ (S₀ : Finset (Fin (2 * k))), S₀.card = k →
      (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) =>
        S₀.image (fun u => (π u).val + 2) ∈ A).card * F.card =
        Fintype.card (Equiv.Perm (Fin (2 * k))) * A.card

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2.H1 := by
  intro hNoRP hOrbit D hD hSound hMono
  by_cases hSparse : ∃ k : ℕ, 2 ≤ k ∧
      let m := 2 * k + 4
      let G := fun (S T U : Finset ℕ) => List.ofFn fun p : Fin (m * m) =>
        let i := p.val / m
        let j := p.val % m
        if i = 0 then decide (j = 1 ∨ j ∈ T)
        else if i = 1 then decide (j ∈ U)
        else decide (i ∈ S ∧ j ∈ S)
      let F := (Finset.Ico 2 (2 * k + 2)).powersetCard k
      2 * (F.filter fun S => D (G S S S) = true).card ≤ F.card
  · rcases hSparse with ⟨k, hk, hle⟩
    refine ⟨k, hk, fun n hn => ?_⟩
    set m := 2 * k + 4
    set G := fun (S T U : Finset ℕ) => List.ofFn fun p : Fin (m * m) =>
      let i := p.val / m
      let j := p.val % m
      if i = 0 then decide (j = 1 ∨ j ∈ T)
      else if i = 1 then decide (j ∈ U)
      else decide (i ∈ S ∧ j ∈ S)
    set F := (Finset.Ico 2 (2 * k + 2)).powersetCard k
    set d := F.card
    set A := F.filter fun S => D (G S S S) = true
    have hd_ge2 : 2 ≤ d := by
      have h1 : Finset.Ico 2 (k + 2) ∈ F := by
        rw [Finset.mem_powersetCard]; exact ⟨Finset.Ico_subset_Ico_right (by omega), by simp⟩
      have h2 : Finset.Ico 3 (k + 3) ∈ F := by
        rw [Finset.mem_powersetCard]; exact ⟨Finset.Ico_subset_Ico (by omega) (by omega), by simp⟩
      have hne : Finset.Ico 2 (k + 2) ≠ Finset.Ico 3 (k + 3) := by
        intro h
        have hmem : 2 ∈ Finset.Ico 2 (k + 2) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
        rw [h, Finset.mem_Ico] at hmem; omega
      have hsub : ({Finset.Ico 2 (k + 2), Finset.Ico 3 (k + 3)} : Finset (Finset ℕ)) ⊆ F := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hsub
      rw [Finset.card_pair hne] at this; exact this
    have hd3_pos : 1 ≤ d ^ 3 - 1 := by
      have : 8 ≤ d ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ d ^ 3 := Nat.pow_le_pow_left hd_ge2 3
      omega
    refine ⟨1, 1, 1, Nat.one_pos, Nat.one_pos, Nat.one_pos, ?_,
      fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, fun _ _ _ => 0, ?_, ?_⟩
    · have : 1 ≤ (d ^ 3 - 1) ^ n := Nat.one_le_pow n _ hd3_pos
      simpa using this
    · intro i j l; exact ⟨0, by simp⟩
    · set I := Fin n → ↥F
      set T : I → I → I → ℚ := fun i j l =>
        if ∀ s, D (G (i s).val (j s).val (l s).val) = true then 1 else 0
      have hW0 : ∀ i j l : I,
          (∑ _u : Fin 1, ∑ _v : Fin 1, ∑ _w : Fin 1, (0 : ℚ) * 0 * 0) = 0 := fun _ _ _ => by simp
      have hT_diag : ∀ i j l : I, T i j l = 1 → i = j ∧ j = l ∧ ∀ s, (i s).val ∈ A := by
        intro i j l hT
        have hall : ∀ s, D (G (i s).val (j s).val (l s).val) = true := by
          dsimp only [T] at hT
          split_ifs at hT with h
          · exact h
          · norm_num at hT
        have hijl : ∀ s, (i s).val = (j s).val ∧ (j s).val = (l s).val := fun s =>
          (OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2.shared_index
            k hk (i s).val (j s).val (l s).val (i s).prop (j s).prop (l s).prop).mp
            (hSound _ (hall s))
        refine ⟨funext fun s => Subtype.ext (hijl s).1, funext fun s => Subtype.ext (hijl s).2, fun s => ?_⟩
        rw [Finset.mem_filter]
        refine ⟨(i s).prop, ?_⟩
        have h1 := hall s
        rw [← (hijl s).1, ← (hijl s).2, ← (hijl s).1] at h1
        exact h1
      have hT_sq : ∀ i j l : I,
          (T i j l - 0 - (2 : ℚ) ^ (n * n) * (0 : ℤ)) ^ 2 =
            if i = j ∧ j = l ∧ ∀ s, (i s).val ∈ A then 1 else 0 := by
        intro i j l
        rw [Int.cast_zero, mul_zero, sub_zero, sub_zero]
        by_cases h : i = j ∧ j = l ∧ ∀ s, (i s).val ∈ A
        · rcases h with ⟨rfl, rfl, hA⟩
          have hall : ∀ s, D (G (i s).val (i s).val (i s).val) = true := fun s =>
            (Finset.mem_filter.mp (hA s)).2
          rw [if_pos ⟨rfl, rfl, hA⟩]
          have hT1 : T i i i = 1 := if_pos hall
          rw [hT1, one_pow]
        · have hT0 : T i j l = 0 := by
            dsimp only [T]
            split_ifs with hall
            · exfalso; exact h (hT_diag i j l (by simp [T, hall]))
            · rfl
          rw [hT0, if_neg h]; norm_num
      have hsum_eq :
          (∑ i : I, ∑ j : I, ∑ l : I,
            (T i j l - (∑ _u : Fin 1, ∑ _v : Fin 1, ∑ _w : Fin 1, (0 : ℚ) * 0 * 0) -
              (2 : ℚ) ^ (n * n) * (0 : ℤ)) ^ 2) = ((A.card ^ n : ℕ) : ℚ) := by
        have hterm : ∀ i j l : I,
            (T i j l - (∑ _u : Fin 1, ∑ _v : Fin 1, ∑ _w : Fin 1, (0 : ℚ) * 0 * 0) -
              (2 : ℚ) ^ (n * n) * (0 : ℤ)) ^ 2 =
            if i = j ∧ j = l ∧ ∀ s, (i s).val ∈ A then 1 else 0 := fun i j l => by
          rw [hW0 i j l, hT_sq i j l]
        simp_rw [hterm]
        have hinner : ∀ i : I,
            (∑ j : I, ∑ l : I, (if i = j ∧ j = l ∧ ∀ s, (i s).val ∈ A then (1 : ℚ) else 0)) =
              if ∀ s, (i s).val ∈ A then 1 else 0 := by
          intro i
          rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · simp only [true_and]
            · intro l _ hli; simp [Ne.symm hli]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro j _ hji
            apply Finset.sum_eq_zero
            intro l _; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        simp only [hinner]
        rw [Finset.sum_boole]
        congr 1
        let A' : Finset ↥F := Finset.univ.filter (fun x : ↥F => x.val ∈ A)
        have hA'_card : A'.card = A.card := by
          have hbi : A'.image Subtype.val = A := by
            ext x
            simp only [A', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨y, hy, rfl⟩; exact hy
            · intro hx; exact ⟨⟨x, (Finset.mem_filter.mp hx).1⟩, hx, rfl⟩
          rw [← hbi, Finset.card_image_of_injective _ Subtype.val_injective]
        have hpi : (Finset.univ.filter fun i : I => ∀ s, (i s).val ∈ A) =
            Fintype.piFinset (fun _ : Fin n => A') := by
          ext i
          rw [Finset.mem_filter, Fintype.mem_piFinset]
          simp [A']
        rw [hpi, Fintype.card_piFinset]
        simp [hA'_card]
      dsimp only
      change (n : ℚ) * (∑ i : I, ∑ j : I, ∑ l : I,
        (T i j l - (∑ _u : Fin 1, ∑ _v : Fin 1, ∑ _w : Fin 1, (0 : ℚ) * 0 * 0) -
          (2 : ℚ) ^ (n * n) * (0 : ℤ)) ^ 2) ≤ (d : ℚ) ^ n
      rw [hsum_eq]
      have hnat : n * A.card ^ n ≤ d ^ n := by
        have hn2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
        calc n * A.card ^ n ≤ 2 ^ n * A.card ^ n := Nat.mul_le_mul_right _ hn2
          _ = (2 * A.card) ^ n := (Nat.mul_pow 2 A.card n).symm
          _ ≤ d ^ n := Nat.pow_le_pow_left hle n
      exact_mod_cast hnat
  · exfalso
    apply hNoRP
    refine ⟨D, hD, fun k hk H hHlen => ⟨fun π hacc => clique_of_liftG hk π H (hSound _ hacc), fun hcl => ?_⟩⟩
    set F := (Finset.Ico 2 (2 * k + 2)).powersetCard k
    set m := 2 * k + 4
    set G := fun (S T U : Finset ℕ) => List.ofFn fun p : Fin (m * m) =>
      let i := p.val / m
      let j := p.val % m
      if i = 0 then decide (j = 1 ∨ j ∈ T)
      else if i = 1 then decide (j ∈ U)
      else decide (i ∈ S ∧ j ∈ S)
    set A := F.filter fun S => D (G S S S) = true
    have hdense : F.card < 2 * A.card := by
      by_contra hle; exact hSparse ⟨k, hk, Nat.not_lt.mp hle⟩
    rcases hcl with ⟨s, hnd, hslen, hslt, hsedge⟩
    let s0 := s.take k
    have hs0_len : s0.length = k := by simp [s0, hslen]
    have hs0_nd : s0.Nodup := hnd.take
    have hs0_lt : ∀ u ∈ s0, u < 2 * k := fun u hu => hslt u (List.mem_of_mem_take hu)
    let S₀ : Finset (Fin (2 * k)) := Finset.univ.filter (fun u : Fin (2 * k) => u.val ∈ s0)
    have hS₀_card : S₀.card = k := by
      have himg : S₀.image Fin.val = s0.toFinset := by
        ext x
        simp only [S₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
        constructor
        · rintro ⟨u, hu, rfl⟩; exact hu
        · intro hx; exact ⟨⟨x, hs0_lt x hx⟩, hx, rfl⟩
      rw [← Finset.card_image_of_injective S₀ Fin.val_injective, himg, List.toFinset_card_of_nodup hs0_nd, hs0_len]
    have hS₀_cl : ∀ u ∈ S₀, ∀ v ∈ S₀, u.val < v.val → H[u.val * (2 * k) + v.val]? = some true := by
      intro u hu v hv huv
      exact hsedge u.val (List.mem_of_mem_take (Finset.mem_filter.mp hu).2)
        v.val (List.mem_of_mem_take (Finset.mem_filter.mp hv).2) huv
    have hsub : (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) =>
        S₀.image (fun u => (π u).val + 2) ∈ A) ⊆
        (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) => D (liftG k π H) = true) := by
      intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hDG : D (G (S₀.image fun u => (π u).val + 2) (S₀.image fun u => (π u).val + 2)
          (S₀.image fun u => (π u).val + 2)) = true := (Finset.mem_filter.mp hπ.2).2
      obtain ⟨hlen_eq, hle_entry⟩ := g_le_liftG π H S₀ hS₀_cl
      exact hMono _ _ hlen_eq hle_entry hDG
    have hcard_le := Finset.card_le_card hsub
    have horb := hOrbit k hk A (Finset.filter_subset _ F) S₀ hS₀_card
    have hF_pos : 0 < F.card := by
      have : Finset.Ico 2 (k + 2) ∈ F := by
        rw [Finset.mem_powersetCard]; exact ⟨Finset.Ico_subset_Ico_right (by omega), by simp⟩
      exact Finset.card_pos.mpr ⟨_, this⟩
    have hP_pos : 0 < Fintype.card (Equiv.Perm (Fin (2 * k))) := Fintype.card_pos
    have hmul : Fintype.card (Equiv.Perm (Fin (2 * k))) * F.card <
        2 * (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) =>
          S₀.image (fun u => (π u).val + 2) ∈ A).card * F.card := by
      rw [mul_assoc, horb]
      have : Fintype.card (Equiv.Perm (Fin (2 * k))) * F.card <
          Fintype.card (Equiv.Perm (Fin (2 * k))) * (2 * A.card) :=
        Nat.mul_lt_mul_of_pos_left hdense hP_pos
      linarith
    have hlt1 : Fintype.card (Equiv.Perm (Fin (2 * k))) <
        2 * (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * k)) =>
          S₀.image (fun u => (π u).val + 2) ∈ A).card :=
      Nat.lt_of_mul_lt_mul_right hmul
    exact lt_of_lt_of_le hlt1 (Nat.mul_le_mul_left 2 hcard_le)

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R2_H1_R2
