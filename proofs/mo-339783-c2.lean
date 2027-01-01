import OMAStatements.S_mo_339783_c2
import Mathlib

namespace FN339783

open MvPolynomial OMA.S_mo_339783_c2

def e : Fin 6 → ℂ := ![1, 1, 1, -1, -1, -1]
def S (x : Fin 6 → ℂ) : ℂ := x 0 + x 1 + x 2 - x 3 - x 4 - x 5

lemma e_sq (i : Fin 6) : e i * e i = 1 := by fin_cases i <;> simp [e]
lemma e_ne (i : Fin 6) : e i ≠ 0 := fun h => by simpa [h] using e_sq i

lemma evF (x : Fin 6 → ℂ) : eval x F =
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2 - x 4 ^ 2 - x 5 ^ 2 - S x ^ 2 := by simp [F, s, S]
lemma evG (x : Fin 6 → ℂ) : eval x G =
    x 0 ^ 3 + x 1 ^ 3 + x 2 ^ 3 - x 3 ^ 3 - x 4 ^ 3 - x 5 ^ 3 - S x ^ 3 := by simp [G, s, S]

lemma C2 : (C 2 : MvPolynomial (Fin 6) ℂ) = 2 := map_ofNat C 2
lemma C3 : (C 3 : MvPolynomial (Fin 6) ℂ) = 3 := map_ofNat C 3

lemma dF (i : Fin 6) : pderiv i F = C (2 * e i) * (X i - s) := by
  fin_cases i <;> simp [F, s, e, pderiv_X, Derivation.leibniz_pow, C2] <;> ring
lemma dG (i : Fin 6) : pderiv i G = C (3 * e i) * (X i ^ 2 - s ^ 2) := by
  fin_cases i <;> simp [G, s, e, pderiv_X, Derivation.leibniz_pow, C3] <;> ring
lemma ds (i : Fin 6) : pderiv i s = C (e i) := by
  fin_cases i <;> simp [s, e, pderiv_X, Pi.single_apply]
lemma es (x : Fin 6 → ℂ) : eval x s = S x := by simp [s, S]

lemma edF (x) (i : Fin 6) : eval x (pderiv i F) = 2 * e i * (x i - S x) := by simp [dF, es]
lemma edG (x) (i : Fin 6) : eval x (pderiv i G) = 3 * e i * (x i ^ 2 - S x ^ 2) := by simp [dG, es]
lemma eF2 (x) (i j : Fin 6) : eval x (pderiv i (pderiv j F)) =
    2 * e j * ((if i = j then 1 else 0) - e i) := by
  rw [dF]; simp [ds, pderiv_X, Pi.single_apply, eq_comm]
lemma eG2 (x) (i j : Fin 6) : eval x (pderiv i (pderiv j G)) =
    3 * e j * (2 * x j * (if i = j then 1 else 0) - 2 * S x * e i) := by
  rw [dG]
  by_cases h : i = j
  · subst h; simp [ds, es, Derivation.leibniz_pow, mul_assoc]
  · simp [ds, es, pderiv_X, h, Ne.symm h, Derivation.leibniz_pow, mul_assoc]

lemma hess_eq (l m : ℂ) (x v w : Fin 6 → ℂ) : l * hess F x v w + m * hess G x v w =
    ∑ j, e j * ((2 * l + 6 * m * x j) * v j - (2 * l + 6 * m * S x) * ∑ i, e i * v i) * w j := by
  simp only [hess, eF2, eG2, Fin.sum_univ_six]
  simp
  ring

/-- Coordinates of a listed vector as numbers. -/
lemma listed_num {b : Fin 6 → Bool} (h : Listed b) :
    (∀ i, pt b i = 0 ∨ pt b i = 1) ∧ (S (pt b) = 0 ∨ S (pt b) = 1) ∧ ∃ i, pt b i = 1 := by
  refine ⟨fun i => by unfold pt; split_ifs <;> simp, ?_, ?_⟩
  · have hc : ∀ i, pt b i = ((b i).toNat : ℂ) := fun i => by unfold pt; cases b i <;> simp
    simp only [S, hc]
    rcases h.2 with h | h
    · left
      have : ((b 0).toNat + (b 1).toNat + (b 2).toNat : ℂ) = (b 3).toNat + (b 4).toNat + (b 5).toNat := by
        exact_mod_cast h
      linear_combination this
    · right
      have : ((b 0).toNat + (b 1).toNat + (b 2).toNat : ℂ) =
          (b 3).toNat + (b 4).toNat + (b 5).toNat + 1 := by exact_mod_cast h
      linear_combination this
  · obtain ⟨i, hi⟩ := h.1; exact ⟨i, by simp [pt, hi]⟩

lemma S_smul (c : ℂ) (x) : S (c • x) = c * S x := by simp [S]; ring

lemma sing_of_listed {b : Fin 6 → Bool} (h : Listed b) {c : ℂ} (hc : c ≠ 0) : IsSing (c • pt b) := by
  obtain ⟨h01, hS, k, hk⟩ := listed_num h
  have h2 : ∀ i, pt b i ^ 2 = pt b i := fun i => by rcases h01 i with h | h <;> simp [h]
  have h3 : ∀ i, pt b i ^ 3 = pt b i := fun i => by rcases h01 i with h | h <;> simp [h]
  have hS2 : S (pt b) ^ 2 = S (pt b) := by rcases hS with h | h <;> simp [h]
  have hS3 : S (pt b) ^ 3 = S (pt b) := by rcases hS with h | h <;> simp [h]
  refine ⟨fun h0 => hc (by simpa [hk] using congrFun h0 k), ?_, ?_, fun i j => ?_⟩
  · rw [evF, S_smul]; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, h2, hS2]; unfold S; ring
  · rw [evG, S_smul]; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, h3, hS3]; unfold S; ring
  · simp only [edF, edG, S_smul, Pi.smul_apply, smul_eq_mul]
    rcases h01 i with h | h <;> rcases h01 j with h' | h' <;> rcases hS with h'' | h'' <;>
      rw [h, h', h''] <;> ring

lemma listed_of_sing {x : Fin 6 → ℂ} (h : IsSing x) :
    ∃ b, ∃ c : ℂ, Listed b ∧ c ≠ 0 ∧ x = c • pt b := by
  classical
  obtain ⟨h0, hF, -, hm⟩ := h
  rw [evF] at hF
  have hm' : ∀ i j, x i = S x ∨ x j = S x ∨ x i = x j := fun i j => by
    have := hm i j
    rw [edF, edF, edG, edG] at this
    have h6 : (6 * (e i * e j)) * ((x i - S x) * ((x j - S x) * (x i - x j))) = 0 := by
      linear_combination -this
    have h7 := (mul_eq_zero.1 h6).resolve_left (by simp [e_ne])
    simpa [sub_eq_zero] using h7
  have hex : ∃ i, x i ≠ S x := by
    by_contra hc; push Not at hc
    have : S x = 0 := by
      have : S x = x 0 + x 1 + x 2 - x 3 - x 4 - x 5 := rfl
      rw [hc 0, hc 1, hc 2, hc 3, hc 4, hc 5] at this
      rw [this]; ring
    exact h0 (funext fun i => by rw [hc i, this]; rfl)
  obtain ⟨k, hk⟩ := hex
  let b : Fin 6 → Bool := fun i => decide (x i ≠ S x)
  have hb : ∀ i, x i = S x + (x k - S x) * ((b i).toNat : ℂ) := fun i => by
    by_cases h : x i = S x
    · simp [b, h]
    · have : x i = x k := ((hm' i k).resolve_left h).resolve_left hk
      have h' : b i = true := by simp [b, h]
      rw [h', this]; simp
  have hbi : ∀ i, ((b i).toNat : ℂ) ^ 2 = (b i).toNat := fun i => by cases b i <;> simp
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p = (b 0).toNat + (b 1).toNat + (b 2).toNat - (b 3).toNat
    - (b 4).toNat - (b 5).toNat := ⟨_, rfl⟩
  have hpc : (p : ℂ) = (b 0).toNat + (b 1).toNat + (b 2).toNat - (b 3).toNat
    - (b 4).toNat - (b 5).toNat := by rw [hp]; push_cast; ring
  have e1 : S x = p * (x k - S x) := by
    have : S x = x 0 + x 1 + x 2 - x 3 - x 4 - x 5 := rfl
    rw [hpc]
    linear_combination this + hb 0 + hb 1 + hb 2 - hb 3 - hb 4 - hb 5
  have hb2 : ∀ i, x i ^ 2 = S x ^ 2 + (x k ^ 2 - S x ^ 2) * ((b i).toNat : ℂ) := fun i => by
    rw [hb i]; linear_combination (x k - S x) ^ 2 * hbi i
  have e2 : S x ^ 2 = p * (x k ^ 2 - S x ^ 2) := by
    rw [hpc]
    linear_combination -hF + hb2 0 + hb2 1 + hb2 2 - hb2 3 - hb2 4 - hb2 5
  have e3 : S x * x k = 0 := by
    linear_combination (x k + S x) * e1 - e2
  have hle : ∀ i, (b i).toNat ≤ 1 := fun i => by cases b i <;> simp
  rcases mul_eq_zero.1 e3 with hs | ht
  · have hp0 : p = 0 := by
      have : (p : ℂ) * x k = 0 := by rw [hs] at e1; linear_combination -e1
      rw [hs] at hk
      exact_mod_cast (mul_eq_zero.1 this).resolve_right hk
    refine ⟨b, x k, ⟨⟨k, by simp [b, hk]⟩, Or.inl (by omega)⟩, by rwa [hs] at hk, funext fun i => ?_⟩
    have := hb i
    rw [hs] at this
    simp only [Pi.smul_apply, smul_eq_mul, pt]
    rw [this]; cases b i <;> simp
  · rw [ht] at e1 hk
    have hp1 : p = -1 := by
      have : ((p : ℂ) + 1) * S x = 0 := by linear_combination e1
      have := (mul_eq_zero.1 this).resolve_right hk.symm
      have h' : ((p + 1 : ℤ) : ℂ) = 0 := by push_cast; exact this
      have := Int.cast_eq_zero.1 h'
      omega
    have hnot : ∀ i, (!b i).toNat + (b i).toNat = 1 := fun i => by cases b i <;> simp
    have n0 := hnot 0; have n1 := hnot 1; have n2 := hnot 2
    have n3 := hnot 3; have n4 := hnot 4; have n5 := hnot 5
    have hL : (!b 0).toNat + (!b 1).toNat + (!b 2).toNat =
        (!b 3).toNat + (!b 4).toNat + (!b 5).toNat + 1 := by omega
    refine ⟨fun i => !b i, S x, ⟨?_, Or.inr hL⟩, hk.symm, funext fun i => ?_⟩
    · by_contra hc; push Not at hc
      have : ∀ i, (!b i).toNat = 0 := fun i => by simpa using hc i
      rw [this, this, this, this, this, this] at hL
      omega
    · have := hb i
      rw [ht] at this
      simp only [Pi.smul_apply, smul_eq_mul, pt]
      have aux : ∀ a : Bool, S x + (0 - S x) * (a.toNat : ℂ) =
          S x * (if (!a) = true then 1 else 0) := by intro a; cases a <;> simp
      rw [this]; exact aux (b i)

lemma node {b : Fin 6 → Bool} (h : Listed b) {c : ℂ} (hc : c ≠ 0) : IsNode (c • pt b) := by
  obtain ⟨h01, hS, k1, hk1⟩ := listed_num h
  have hSd : S (pt b) = pt b 0 + pt b 1 + pt b 2 - pt b 3 - pt b 4 - pt b 5 := rfl
  obtain ⟨q, hq⟩ : ∃ q, q = S (pt b) := ⟨_, rfl⟩
  rw [← hq] at hS hSd
  -- a coordinate that differs from `q`
  have hex : ∃ k, pt b k = 1 - q := by
    by_contra hn; push Not at hn
    have : ∀ i, pt b i = q := fun i => by
      have := hn i
      rcases h01 i with h | h <;> rcases hS with h' | h' <;> rw [h, h'] at this ⊢ <;> simp at this
    rw [this, this, this, this, this, this] at hSd
    have h0 : q = 0 := by linear_combination hSd
    have := this k1
    rw [hk1, h0] at this
    exact one_ne_zero this
  obtain ⟨k, hk⟩ := hex
  have hq1 : 1 - 2 * q ≠ 0 := by rcases hS with h | h <;> rw [h] <;> norm_num
  have gF : ∀ i, eval (c • pt b) (pderiv i F) = 2 * c * (e i * (pt b i - q)) := fun i => by
    rw [edF, S_smul, ← hq]; simp; ring
  have gG : ∀ i, eval (c • pt b) (pderiv i G) = 3 * c ^ 2 * (e i * (pt b i - q)) := fun i => by
    rw [edG, S_smul, ← hq]
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases h01 i with h | h <;> rcases hS with h' | h' <;> rw [h, h'] <;> ring
  have dF' : ∀ v, diff F (c • pt b) v = 2 * c * ∑ i, e i * (pt b i - q) * v i := fun v => by
    simp only [diff, gF, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have dG' : ∀ v, diff G (c • pt b) v = 3 * c ^ 2 * ∑ i, e i * (pt b i - q) * v i := fun v => by
    simp only [diff, gG, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hgk : e k * (pt b k - q) ≠ 0 := by
    rw [hk]; exact mul_ne_zero (e_ne k) (by convert hq1 using 1; ring)
  refine ⟨⟨Pi.single k 1, Or.inl ?_⟩, 3 * c, -2, Or.inr (by norm_num), fun v => ?_, fun v hv _ hw => ?_⟩
  · rw [dF']
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hc) hgk
  · rw [dF', dG']; ring
  rw [dF'] at hv
  obtain ⟨E, hE⟩ : ∃ E, E = ∑ i, e i * v i := ⟨_, rfl⟩
  -- test vectors
  have key : ∀ i, (e i * ((1 - 2 * pt b i) * v i - (1 - 2 * q) * E)) * (e k * (pt b k - q)) =
      (e k * ((1 - 2 * pt b k) * v k - (1 - 2 * q) * E)) * (e i * (pt b i - q)) := fun i => by
    let w : Fin 6 → ℂ := fun j => (e k * (pt b k - q)) * (if j = i then 1 else 0)
      - (e i * (pt b i - q)) * (if j = k then 1 else 0)
    have hpick : ∀ (L : Fin 6 → ℂ), ∑ j, L j * w j =
        L i * (e k * (pt b k - q)) - L k * (e i * (pt b i - q)) := fun L => by
      simp only [w, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hw0 : ∑ j, e j * (pt b j - q) * w j = 0 := by rw [hpick]; ring
    have := hw w (by rw [dF', hw0, mul_zero]) (by rw [dG', hw0, mul_zero])
    rw [hess_eq, hpick, S_smul, ← hq, ← hE] at this
    simp only [Pi.smul_apply, smul_eq_mul] at this
    have h6 : (6 * c) * ((e i * ((1 - 2 * pt b i) * v i - (1 - 2 * q) * E)) * (e k * (pt b k - q)) -
      (e k * ((1 - 2 * pt b k) * v k - (1 - 2 * q) * E)) * (e i * (pt b i - q))) = 0 := by
      linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left (by simp [hc]))
  have hsame : ∀ i, pt b i = q → v i = E := fun i hi => by
    have := key i
    rw [hi, sub_self, mul_zero, mul_zero] at this
    have := (mul_eq_zero.1 this).resolve_right hgk
    have := (mul_eq_zero.1 this).resolve_left (e_ne i)
    have : (1 - 2 * q) * (v i - E) = 0 := by linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hq1)
  have hdiff : ∀ i, pt b i = 1 - q → v i = v k := fun i hi => by
    have := key i
    rw [hi, hk] at this
    have h6 : (e i * e k * ((1 - 2 * q) * (1 - 2 * q))) * (v i - v k) = 0 := by
      linear_combination -this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left (by simp [e_ne, hq1]))
  have hv' : ∀ i, v i = if b i then (if q = 0 then v k else E) else (if q = 0 then E else v k) := fun i => by
    by_cases hb : b i = true
    · have hp : pt b i = 1 := by simp [pt, hb]
      rcases hS with h | h
      · simp only [hb, h, if_true]; exact hdiff i (by rw [hp, h]; ring)
      · simp only [hb, h, if_true, one_ne_zero, if_false]; exact hsame i (by rw [hp, h])
    · have hp : pt b i = 0 := by simp [pt, hb]
      rcases hS with h | h
      · simp only [hb, h, if_true]; exact hsame i (by rw [hp, h])
      · simp only [hb, h, one_ne_zero, if_false]; exact hdiff i (by rw [hp, h]; ring)
  have hE' : E = v 0 + v 1 + v 2 - v 3 - v 4 - v 5 := by
    rw [hE, Fin.sum_univ_six]; simp [e]; ring
  rcases hS with h | h
  · have hv2 : ∀ i, v i = E + (v k - E) * pt b i := fun i => by
      rw [hv' i]; simp only [h, if_true, pt]; split_ifs <;> ring
    have hE0 : E = 0 := by
      rw [h] at hSd
      linear_combination hE' + hv2 0 + hv2 1 + hv2 2 - hv2 3 - hv2 4 - hv2 5 - (v k - E) * hSd
    refine ⟨v k / c, funext fun i => ?_⟩
    rw [hv2 i, hE0]; simp; field_simp
  · have hv2 : ∀ i, v i = v k + (E - v k) * pt b i := fun i => by
      rw [hv' i]; simp only [h, one_ne_zero, if_false, pt]; split_ifs <;> ring
    have hE0 : v k = 0 := by
      rw [h] at hSd
      linear_combination hE' + hv2 0 + hv2 1 + hv2 2 - hv2 3 - hv2 4 - hv2 5 - (E - v k) * hSd
    refine ⟨E / c, funext fun i => ?_⟩
    rw [hv2 i, hE0]; simp; field_simp

instance : DecidablePred Listed := fun b => by unfold Listed; infer_instance

lemma card_listed : Nat.card {b // Listed b} = 34 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

lemma pt_ne {b} (h : Listed b) : pt b ≠ 0 := fun h0 => by
  obtain ⟨i, hi⟩ := h.1
  simpa [pt, hi] using congrFun h0 i

lemma pt_inj {b b'} (h : Listed b) {a : ℂ} (hab : a • pt b' = pt b) : b = b' := by
  obtain ⟨i, hi⟩ := h.1
  have h1 := congrFun hab i
  have ha : a = 1 := by
    simp only [Pi.smul_apply, pt, hi, if_true, smul_eq_mul] at h1
    by_cases hb : b' i = true <;> simp [hb] at h1; exact h1
  funext j
  have := congrFun hab j
  rw [ha, one_smul] at this
  simp only [pt] at this
  by_cases h1 : b j = true <;> by_cases h2 : b' j = true <;> simp_all

lemma sing_iff (x) : IsSing x ↔ ∃ b, ∃ c : ℂ, Listed b ∧ c ≠ 0 ∧ x = c • pt b :=
  ⟨listed_of_sing, fun ⟨_, _, h, hc, hx⟩ => hx ▸ sing_of_listed h hc⟩

lemma card_sing : Nat.card {P : Projectivization ℂ (Fin 6 → ℂ) // IsSing P.rep} = 34 := by
  rw [← card_listed]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun b => ⟨Projectivization.mk ℂ (pt b.1) (pt_ne b.2), ?_⟩)
    ⟨fun b b' h => ?_, fun P => ?_⟩)
  · obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (pt b.1) (pt_ne b.2)
    rw [← ha]; exact sing_of_listed b.2 a.ne_zero
  · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 (congrArg Subtype.val h)
    exact Subtype.ext (pt_inj b.2 ha)
  · obtain ⟨b, c, hb, hc, hx⟩ := listed_of_sing P.2
    refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
    show Projectivization.mk ℂ (pt b) _ = P.1
    rw [← P.1.mk_rep, Projectivization.mk_eq_mk_iff']
    exact ⟨c⁻¹, by rw [hx, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

end FN339783

open FN339783 in
theorem OMA.solution : type_of% @OMA.S_mo_339783_c2.main :=
  ⟨sing_iff, fun x hx => by
    obtain ⟨b, c, hb, hc, rfl⟩ := listed_of_sing hx
    exact node hb hc, card_sing⟩
