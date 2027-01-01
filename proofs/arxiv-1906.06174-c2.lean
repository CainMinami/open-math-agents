import OMAStatements.S_arxiv_1906_06174_c2
import Mathlib

open OMA.S_arxiv_1906_06174_c2

namespace Antipal

lemma app_append (φ : Morphism) (v w : List Bool) : app φ (v ++ w) = app φ v ++ app φ w := by
  simp [app]

lemma app_single (φ : Morphism) (a : Bool) : app φ [a] = φ a := by simp [app]

lemma exch_append (v w : List Bool) : exch (v ++ w) = exch w ++ exch v := by simp [exch]

lemma exch_exch (v : List Bool) : exch (exch v) = v := by
  simp [exch, List.map_reverse, Function.comp_def]

lemma factor_length (u : ℕ → Bool) (i k : ℕ) : (factor u i k).length = k := by simp [factor]

lemma factor_get (u : ℕ → Bool) (i k j : ℕ) (h : j < (factor u i k).length) :
    (factor u i k)[j] = u (i + j) := by simp [factor]

lemma factor_add (u : ℕ → Bool) (i k l : ℕ) :
    factor u i (k + l) = factor u i k ++ factor u (i + k) l := by
  simp [factor, List.range_add, Function.comp_def, add_assoc]

/-- The image of a factor is a factor, at the expected position. -/
lemma app_factor {φ : Morphism} {u : ℕ → Bool} (h : IsFixedPoint φ u) (i k : ℕ) :
    app φ (factor u i k) =
      factor u (app φ (factor u 0 i)).length (app φ (factor u i k)).length := by
  have h1 := h (i + k)
  rw [factor_add, zero_add, app_append, List.length_append, factor_add, zero_add] at h1
  exact (List.append_inj h1 (by rw [factor_length])).2

lemma exch_factor {u : ℕ → Bool} {i k : ℕ} (h : exch (factor u i k) = factor u i k) (j : ℕ)
    (hj : j < k) : u (i + j) = !u (i + (k - 1 - j)) := by
  have h1 : (factor u i k)[j]'(by rw [factor_length]; exact hj) = u (i + j) := factor_get ..
  have h2 : (exch (factor u i k))[j]? = (factor u i k)[j]? := by rw [h]
  rw [← h1]
  have h3 : j < (exch (factor u i k)).length := by rw [h, factor_length]; exact hj
  have h4 : (exch (factor u i k))[j] = (factor u i k)[j]'(by rw [factor_length]; exact hj) := by
    simp only [h]
  rw [← h4]
  simp only [exch, List.getElem_reverse, List.getElem_map, List.length_map, factor_length,
    factor_get]

lemma const_not_primitive {φ : Morphism} {b : Bool} (h : ∀ x ∈ φ b, x = b) : ¬ Primitive φ := by
  rintro ⟨k, hk⟩
  have : ∀ k, ∀ x ∈ (app φ)^[k] [b], x = b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply'] at hx
      obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.1 hx
      rw [ih y hy] at hxy
      exact h x hxy
  have h1 := this k (!b) (hk b (!b))
  cases b <;> simp at h1

/-! Uniform morphisms of length two. -/

lemma length_app_two {φ : Morphism} (h : ∀ a, (φ a).length = 2) (w : List Bool) :
    (app φ w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have : app φ (a :: w) = φ a ++ app φ w := by simp [app]
    rw [this, List.length_append, ih, h]; simp; ring

lemma two_letters {φ : Morphism} {u : ℕ → Bool} (hl : ∀ a, (φ a).length = 2)
    (h : IsFixedPoint φ u) (n : ℕ) : φ (u n) = [u (2 * n), u (2 * n + 1)] := by
  have h1 := app_factor h n 1
  rw [length_app_two hl, length_app_two hl, factor_length, factor_length] at h1
  have e : factor u n 1 = [u n] := by simp [factor]
  rw [e, app_single] at h1
  rw [h1]
  simp [factor, List.range_succ]

lemma doubling_not {u : ℕ → Bool} (b : Bool) (h0 : ∀ n, u (2 * n) = b)
    (h1 : ∀ n, u (2 * n + 1) = !u n) : ¬ Antipalindromic u := by
  intro h
  obtain ⟨i, k, hk, hE⟩ := h 8
  have hp := fun j hj => exch_factor hE j hj
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · obtain ⟨t, ht1, ht2⟩ : ∃ t, i ≤ 8 * t + 3 ∧ 8 * t + 3 < i + k :=
      ⟨(i + 4) / 8, by omega, by omega⟩
    have h2 := hp (8 * t + 3 - i) (by omega)
    have e1 : i + (8 * t + 3 - i) = 2 * (2 * (2 * t) + 1) + 1 := by omega
    have e2 : i + (k - 1 - (8 * t + 3 - i)) = 2 * (i + m - 4 * t - 2) := by omega
    rw [e1, e2, h1, h1, h0, h0] at h2
    cases b <;> simp at h2
  · have h2 := hp m (by omega)
    have e : k - 1 - m = m := by omega
    rw [e] at h2
    cases h3 : u (i + m) <;> simp [h3] at h2

lemma case_two (φ : Morphism) (u : ℕ → Bool) (h0 : (φ false).length = 2)
    (h1 : (φ true).length = 2) (hp : Primitive φ) (hf : IsFixedPoint φ u)
    (ha : Antipalindromic u) : ClassA1 φ ∨ ClassA1 fun a => app φ (φ a) := by
  have hl : ∀ a, (φ a).length = 2 := by intro a; cases a <;> assumption
  have ht := two_letters hl hf
  obtain ⟨a, b, hab⟩ := List.length_eq_two.1 h0
  obtain ⟨c, d, hcd⟩ := List.length_eq_two.1 h1
  have hp0 : ¬ (a = false ∧ b = false) := by
    rintro ⟨rfl, rfl⟩
    exact const_not_primitive (b := false) (by simp [hab]) hp
  have hp1 : ¬ (c = true ∧ d = true) := by
    rintro ⟨rfl, rfl⟩
    exact const_not_primitive (b := true) (by simp [hcd]) hp
  have h00 := ht 0
  have hdouble : ∀ b : Bool, (∀ x, φ x = [b, !x]) → False := by
    intro b hb
    refine doubling_not (u := u) b (fun n => ?_) (fun n => ?_) ha
    · have := ht n; rw [hb] at this; simp at this; exact this.1.symm
    · have := ht n; rw [hb] at this; simp at this; rw [this.2, Bool.not_not]
  have hfix : ∀ x, φ x ≠ [!x, true] ∧ φ x ≠ [!x, false] ∨ u 0 ≠ x := by
    intro x
    by_cases hx : u 0 = x
    · left
      rw [hx] at h00
      rw [h00]
      cases x <;> simp
    · exact Or.inr hx
  cases a <;> cases b <;> cases c <;> cases d
  all_goals first
    | exact absurd ⟨rfl, rfl⟩ hp0
    | exact absurd ⟨rfl, rfl⟩ hp1
    | (refine (hdouble false ?_).elim
       intro x
       cases x
       · rw [hab]; rfl
       · rw [hcd]; rfl)
    | (refine (hdouble true ?_).elim
       intro x
       cases x
       · rw [hab]; rfl
       · rw [hcd]; rfl)
    | (refine Or.inl ⟨[false, true], [], ?_, rfl, ?_, ?_⟩ <;> simp [hab, hcd, exch]; done)
    | (refine Or.inl ⟨[true, false], [], ?_, rfl, ?_, ?_⟩ <;> simp [hab, hcd, exch]; done)
    | (refine Or.inl ⟨[true, true], [], ?_, rfl, ?_, ?_⟩ <;> simp [hab, hcd, exch]; done)
    | (refine Or.inr ⟨[false, true, true, false], [], ?_, rfl, ?_, ?_⟩ <;>
         simp [hab, hcd, app, exch]; done)
    | (exfalso
       have h2 := hfix false
       have h3 := hfix true
       cases h4 : u 0 <;> simp [h4, hab, hcd] at h2 h3)

/-! Class A₁. -/

lemma exch_s_app {φ : Morphism} {p s : List Bool} (hs : exch s = s) (h0 : φ false = p ++ s)
    (h1 : φ true = exch p ++ s) (w : List Bool) :
    exch (s ++ app φ w) = s ++ app φ (exch w) := by
  have hletter : ∀ a, exch (s ++ φ a) = s ++ φ (!a) := by
    intro a
    cases a
    · simp [h0, h1, exch_append, hs]
    · simp [h0, h1, exch_append, hs, exch_exch]
  induction w using List.reverseRecOn with
  | nil =>
    change exch (s ++ []) = s ++ []
    rw [List.append_nil, hs]
  | append_singleton w a ih =>
    have e1 : exch (w ++ [a]) = (!a) :: exch w := by simp [exch]
    have e2 : app φ ((!a) :: exch w) = φ (!a) ++ app φ (exch w) := by simp [app]
    rw [e1, e2, app_append, app_single, ← List.append_assoc, exch_append, ih, ← List.append_assoc,
      ← List.append_assoc]
    congr 1
    have h2 := hletter a
    rw [exch_append, hs] at h2
    exact h2

lemma factor_suffix {u : ℕ → Bool} {i k : ℕ} {v w : List Bool} (h : factor u i k = v ++ w) :
    factor u (i + v.length) w.length = w := by
  have hk : k = v.length + w.length := by
    rw [← factor_length u i k, h, List.length_append]
  rw [hk, factor_add] at h
  exact (List.append_inj h (by rw [factor_length])).2

lemma length_app_ge {φ : Morphism} {n : ℕ} (h : ∀ a, (φ a).length = n) (w : List Bool) :
    (app φ w).length = n * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have : app φ (a :: w) = φ a ++ app φ w := by simp [app]
    rw [this, List.length_append, ih, h]; simp; ring

lemma class_one (φ : Morphism) (u : ℕ → Bool) (hA : ClassA1 φ) (hp : Primitive φ)
    (hf : IsFixedPoint φ u) : Antipalindromic u := by
  obtain ⟨p, s, hp0, hs, h0, h1⟩ := hA
  have hpl : 1 ≤ p.length := List.length_pos_iff.2 hp0
  obtain ⟨n, hn⟩ : ∃ n, n = p.length + s.length := ⟨_, rfl⟩
  have hlen : ∀ a, (φ a).length = n := by
    intro a; cases a
    · simp [h0, hn]
    · simp [h1, hn, exch]
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    obtain ⟨k, hk⟩ := hp
    have hl : ∀ k, ((app φ)^[k] [false]).length = 1 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', length_app_ge hlen, ih, hn1]
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 (hl k)
    have a1 := hk false false
    have a2 := hk false true
    rw [hx, List.mem_singleton] at a1 a2
    rw [← a1] at a2; simp at a2
  have hstart : ∃ i, 1 ≤ i ∧ u i ≠ u (i + 1) := by
    by_contra hcon
    push Not at hcon
    have hconst : ∀ i, 1 ≤ i → u i = u 1 := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ i hi ih => rw [← hcon i hi, ih]
    refine const_not_primitive (φ := φ) (b := u 1) ?_ hp
    intro x hx
    have h2 := app_factor hf 1 1
    have e : factor u 1 1 = [u 1] := by simp [factor]
    rw [e, app_single, length_app_ge hlen, factor_length] at h2
    rw [h2] at hx
    simp only [factor, List.mem_map, List.mem_range] at hx
    obtain ⟨j, _, rfl⟩ := hx
    exact hconst _ (by omega)
  have key : ∀ m, ∃ i k, 1 ≤ i ∧ m + 2 ≤ k ∧ exch (factor u i k) = factor u i k := by
    intro m
    induction m with
    | zero =>
      obtain ⟨i, hi, hne⟩ := hstart
      refine ⟨i, 2, hi, le_rfl, ?_⟩
      have e : factor u i 2 = [u i, u (i + 1)] := by simp [factor, List.range_succ]
      rw [e]
      cases h2 : u i <;> cases h3 : u (i + 1) <;> simp_all [exch]
    | succ m ih =>
      obtain ⟨i, k, hi, hk, hE⟩ := ih
      obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have h2 := app_factor hf i (1 + k)
      obtain ⟨q, hq, hql⟩ : ∃ q, φ (u i) = q ++ s ∧ 1 ≤ q.length := by
        cases u i
        · exact ⟨p, h0, hpl⟩
        · exact ⟨exch p, h1, by simpa [exch] using hpl⟩
      have e : app φ (factor u i (1 + k)) = q ++ (s ++ app φ (factor u (i + 1) k)) := by
        have e' : factor u i 1 = [u i] := by simp [factor]
        rw [factor_add, app_append, e', app_single, hq, List.append_assoc]
      have h3 := h2.symm
      rw [e] at h3
      have h4 := factor_suffix h3
      refine ⟨(app φ (factor u 0 i)).length + q.length,
        (s ++ app φ (factor u (i + 1) k)).length, by omega, ?_, ?_⟩
      · rw [List.length_append, length_app_ge hlen, factor_length]
        nlinarith
      · rw [h4, exch_s_app hs h0 h1, hE]
  intro L
  obtain ⟨i, k, _, hk, hE⟩ := key L
  exact ⟨i, k, by omega, hE⟩

/-! Class A₂. -/

lemma thue_rev (v : List Bool) : app thue v.reverse = exch (app thue v) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have e : app thue (a :: v) = [a, !a] ++ app thue v := by simp [app, thue]
    rw [List.reverse_cons, app_append, ih, e, exch_append, app_single]
    simp [exch, thue]

lemma length_thue (v : List Bool) : (app thue v).length = 2 * v.length :=
  length_app_ge (φ := thue) (n := 2) (fun _ => rfl) v

lemma app_thue (φ : Morphism) (W : Bool → List Bool) (hW : ∀ a, φ a = app thue (W a))
    (v : List Bool) : app φ v = app thue (v.flatMap W) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    have e1 : app φ (a :: v) = φ a ++ app φ v := by simp [app]
    rw [e1, ih, hW, List.flatMap_cons, app_append]

lemma pow_rev {x : List Bool} (hx : x.reverse = x) (k : ℕ) :
    (List.replicate k x).flatten.reverse = (List.replicate k x).flatten := by
  rw [List.reverse_flatten]; simp [hx]

lemma pow_comm (x : List Bool) (h k : ℕ) :
    (List.replicate h x).flatten ++ (List.replicate k x).flatten =
      (List.replicate k x).flatten ++ (List.replicate h x).flatten := by
  rw [← List.flatten_append, ← List.flatten_append, List.replicate_append_replicate,
    List.replicate_append_replicate, add_comm]

lemma pow_shift (x y : List Bool) (h : ℕ) :
    x ++ (List.replicate h (y ++ x)).flatten = (List.replicate h (x ++ y)).flatten ++ x := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons]
    simp only [List.append_assoc] at ih ⊢
    rw [ih]

lemma class_two (φ : Morphism) (u : ℕ → Bool) (hA : ClassA2 φ) (hf : IsFixedPoint φ u) :
    Antipalindromic u := by
  obtain ⟨w, k, h, hw, h0, h1⟩ := hA
  obtain ⟨x, hx⟩ : ∃ x, x = w.reverse ++ w := ⟨_, rfl⟩
  have hxr : x.reverse = x := by simp [hx]
  rw [← hx] at h0 h1
  let W : Bool → List Bool := fun a => match a with
    | false => w ++ (List.replicate k x).flatten
    | true => (List.replicate h x).flatten ++ w.reverse
  have hW : ∀ a, φ a = app thue (W a) := by intro a; cases a <;> assumption
  have hWne : ∀ a, 1 ≤ (W a).length := by
    have := List.length_pos_iff.2 hw
    intro a; cases a <;> simp [W] <;> omega
  -- the two products are palindromes
  have hpal : ∀ a, (W a ++ W (!a)).reverse = W a ++ W (!a) := by
    intro a
    cases a
    · simp only [W, Bool.not_false, List.reverse_append, List.reverse_reverse, pow_rev hxr,
        List.append_assoc]
      congr 1
      rw [← List.append_assoc, pow_comm, List.append_assoc]
    · have e : W true ++ W (!true) = (List.replicate (h + (1 + k)) x).flatten := by
        simp only [W, Bool.not_true, List.append_assoc]
        rw [← List.replicate_append_replicate, List.flatten_append,
          ← List.replicate_append_replicate, List.flatten_append]
        simp [hx]
      rw [e, pow_rev hxr]
  have hWrev : ∀ v : List Bool, v.reverse = v →
      ((app thue v).flatMap W).reverse = (app thue v).flatMap W := by
    have gen : ∀ v : List Bool,
        ((app thue v).flatMap W).reverse = (app thue v.reverse).flatMap W := by
      intro v
      induction v with
      | nil => rfl
      | cons a v ih =>
        have e : app thue (a :: v) = [a, !a] ++ app thue v := by simp [app, thue]
        rw [List.reverse_cons, app_append, app_single, e, List.flatMap_append,
          List.reverse_append, ih, List.flatMap_append]
        congr 1
        have := hpal a
        simpa [thue] using this
    intro v hv
    rw [gen, hv]
  have hlen : ∀ v : List Bool, v.length ≤ (v.flatMap W).length := by
    intro v
    induction v with
    | nil => simp
    | cons a v ih =>
      have := hWne a
      rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
  have key : ∀ m, ∃ (v : List Bool) (i : ℕ), m + 1 ≤ v.length ∧ v.reverse = v ∧
      factor u i (app thue v).length = app thue v := by
    intro m
    induction m with
    | zero =>
      have h2 := app_factor hf 0 1
      have e : factor u 0 1 = [u 0] := by simp [factor]
      have e0 : factor u 0 0 = [] := rfl
      rw [e, app_single, hW, e0] at h2
      obtain ⟨c, t, hct⟩ := List.length_pos_iff_exists_cons.1 (hWne (u 0))
      refine ⟨[c], 0, le_rfl, rfl, ?_⟩
      have e2 : app thue (c :: t) = app thue [c] ++ app thue t := by simp [app]
      rw [hct, e2, List.length_append, factor_add] at h2
      exact (List.append_inj h2 (by rw [factor_length])).1.symm
    | succ m ih =>
      obtain ⟨v, i, hv, hvr, hfac⟩ := ih
      have h2 := app_factor hf i (app thue v).length
      rw [hfac, app_thue φ W hW] at h2
      refine ⟨(app thue v).flatMap W, _, ?_, hWrev v hvr, h2.symm⟩
      have := hlen (app thue v)
      rw [length_thue] at this
      omega
  intro L
  obtain ⟨v, i, hv, hvr, hfac⟩ := key L
  refine ⟨i, _, ?_, by rw [hfac, ← thue_rev, hvr]⟩
  rw [length_thue]; omega

end Antipal

open Antipal in
theorem OMA.solution : type_of% @OMA.S_arxiv_1906_06174_c2.main :=
  ⟨case_two, class_one, class_two⟩
