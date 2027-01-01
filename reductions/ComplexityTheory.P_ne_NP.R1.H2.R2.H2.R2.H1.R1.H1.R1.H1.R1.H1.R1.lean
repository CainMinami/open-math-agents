import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Karp (1972) Search Exact Cover by 3-Sets (X3C) to Search Positive 1-in-3 SAT Reduction

Reduces `ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R1.H1` (Search Positive 1-in-3 SAT
not in `P`) to Search Exact Cover by 3-Sets (X3C, Garey-Johnson `[SP2]`) not in `P` (`H1`),
together with polynomial-time computability of the prefix-sum compiler (`H2`) and solver-extraction
closure (`H3`).

## Construction
Given `(elems, sets) : List Bool × List (ℕ × ℕ × ℕ)` with `m = elems.length` ground elements
`0 .. m-1` and `n = sets.length` candidate 3-sets, allocate `N = 2 + n + 2 * n * m` Boolean variables:
- `0` is forced `false` and `1` is forced `true` by the global anchor triple `(0, 0, 1)`.
- `i + 2` (`0 ≤ i < n`) represents selecting set `sets[i]`.
- For each element `x < m`, let `Lx` be the list of variables `i + 2` for sets containing `x`,
  and emit a prefix-OR / exact-one chain `chainAux Lx 0 (2 + n + 2 * n * x)` using dedicated
  auxiliary variables in `[2 + n + 2 * n * x, 2 + n + 2 * n * (x + 1))`.
  Each step `(acc, u, y)` and `(y, z, 0)` enforces `z = acc ∨ u` with `¬(acc ∧ u)`, and the
  terminal triple `(acc, 0, 0)` enforces `acc = true`, so exactly one set covering `x` is selected.
- Both completeness and soundness are proved inline in `x3c_to_pos1in3_spec`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

open ComplexityTheory

private lemma chain_sound_aux (N : ℕ) (a : List Bool) (ha0 : a[0]?.getD false = false) :
    let chainAux : List ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) :=
      List.rec (fun acc _ => [(acc, 0, 0)])
        (fun u _ rec acc base => (acc, u, base) :: (base, base + 1, 0) :: rec (base + 1) (base + 2))
    let oneOf3 := fun (b0 b1 b2 : Bool) =>
      (b0 = true ∧ b1 = false ∧ b2 = false) ∨
      (b0 = false ∧ b1 = true ∧ b2 = false) ∨
      (b0 = false ∧ b1 = false ∧ b2 = true)
    ∀ (vs : List ℕ) (acc base : ℕ),
      acc < N → base + 2 * vs.length ≤ N → (∀ u ∈ vs, u < N) →
      (∀ e ∈ chainAux vs acc base, e.1 < N → e.2.1 < N → e.2.2 < N →
        oneOf3 (a[e.1]?.getD false) (a[e.2.1]?.getD false) (a[e.2.2]?.getD false)) →
      (if a[acc]?.getD false then 1 else 0) + (vs.filter fun u => a[u]?.getD false).length = 1 := by
  intro chainAux oneOf3 vs
  induction vs with
  | nil =>
    intro acc base hacc hbase _ hsat
    have h0 : 0 < N := by omega
    have hmem : (acc, 0, 0) ∈ chainAux [] acc base := List.mem_cons_self
    have h1 := hsat (acc, 0, 0) hmem hacc h0 h0
    dsimp only [oneOf3] at h1
    rw [ha0] at h1
    cases h : a[acc]?.getD false <;> simp [h] at h1 ⊢
  | cons u rest ih =>
    intro acc base hacc hbase huv hsat
    have h0 : 0 < N := by omega
    have hu : u < N := huv u List.mem_cons_self
    have hbase0 : base < N := by simp at hbase; omega
    have hbase1 : base + 1 < N := by simp at hbase; omega
    have hc1 := hsat (acc, u, base) List.mem_cons_self hacc hu hbase0
    have hc2 := hsat (base, base + 1, 0) (List.mem_cons_of_mem _ List.mem_cons_self) hbase0 hbase1 h0
    have hih := ih (base + 1) (base + 2) hbase1 (by simp at hbase; omega)
      (fun v hv => huv v (List.mem_cons_of_mem _ hv))
      (fun e he => hsat e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))
    dsimp only [oneOf3] at hc1 hc2
    rw [ha0] at hc2
    simp only [List.filter_cons]
    cases ha : a[acc]?.getD false <;> cases hbu : a[u]?.getD false <;>
      cases hy : a[base]?.getD false <;> cases hz : a[base + 1]?.getD false <;>
      (rw [ha, hbu, hy] at hc1; rw [hy, hz] at hc2; rw [hz] at hih;
       simp at hc1 hc2 hih ⊢; try omega)

private lemma chain_complete_aux (vs : List ℕ) (acc base : ℕ) (f : ℕ → Bool)
    (hf0 : f 0 = false)
    (hdisj : ∀ u ∈ vs, u < base) (hacc : acc < base)
    (hsum : (if f acc then 1 else 0) + (vs.filter fun u => f u).length = 1) :
    let chainAux : List ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) :=
      List.rec (fun acc _ => [(acc, 0, 0)])
        (fun u _ rec acc base => (acc, u, base) :: (base, base + 1, 0) :: rec (base + 1) (base + 2))
    let oneOf3 := fun (b0 b1 b2 : Bool) =>
      (b0 = true ∧ b1 = false ∧ b2 = false) ∨
      (b0 = false ∧ b1 = true ∧ b2 = false) ∨
      (b0 = false ∧ b1 = false ∧ b2 = true)
    let eval (k : ℕ) : Bool :=
      if base ≤ k ∧ k < base + 2 * vs.length then
        let s := (k - base) / 2
        let pref := f acc || (vs.take (s + 1)).any f
        if (k - base) % 2 = 0 then !pref else pref
      else f k
    ∀ e ∈ chainAux vs acc base, oneOf3 (eval e.1) (eval e.2.1) (eval e.2.2) := by
  intro chainAux oneOf3 eval
  induction vs generalizing acc base f with
  | nil =>
    intro e he
    simp only [chainAux, List.mem_singleton] at he
    subst he
    have hfa : f acc = true := by
      cases h : f acc <;> simp [h] at hsum ⊢
    have he1 : eval acc = true := by
      dsimp only [eval]; rw [if_neg (by simp)]; exact hfa
    have he0 : eval 0 = false := by
      dsimp only [eval]; rw [if_neg (by simp)]; exact hf0
    simp [oneOf3, he1, he0]
  | cons u rest ih =>
    intro e he
    have hu_lt : u < base := hdisj u List.mem_cons_self
    have h0_lt : 0 < base := by omega
    let zval : Bool := f acc || f u
    let yval : Bool := !zval
    let f' : ℕ → Bool := fun k =>
      if k = base then yval else if k = base + 1 then zval else f k
    have heval_eq : ∀ k, eval k =
        (if base + 2 ≤ k ∧ k < base + 2 + 2 * rest.length then
          let s := (k - (base + 2)) / 2
          let pref := f' (base + 1) || (rest.take (s + 1)).any f'
          if (k - (base + 2)) % 2 = 0 then !pref else pref
        else f' k) := by
      intro k
      by_cases hk0 : k = base
      · rw [hk0]
        have h1 : base ≤ base ∧ base < base + 2 * (u :: rest).length := by simp
        have h2 : ¬ (base + 2 ≤ base ∧ base < base + 2 + 2 * rest.length) := by omega
        dsimp only [eval]
        rw [if_pos h1, if_neg h2]
        simp [f', yval, zval]
      · by_cases hk1 : k = base + 1
        · rw [hk1]
          have h1 : base ≤ base + 1 ∧ base + 1 < base + 2 * (u :: rest).length := by simp; omega
          have h2 : ¬ (base + 2 ≤ base + 1 ∧ base + 1 < base + 2 + 2 * rest.length) := by omega
          have hd : (base + 1 - base) / 2 = 0 := by omega
          have hm : (base + 1 - base) % 2 = 1 := by omega
          dsimp only [eval]
          rw [if_pos h1, if_neg h2]
          rw [hd, hm]
          simp [f', zval]
        · by_cases hk2 : base + 2 ≤ k ∧ k < base + 2 + 2 * rest.length
          · have h1 : base ≤ k ∧ k < base + 2 * (u :: rest).length := by simp; omega
            have hdiv : (k - base) / 2 = (k - (base + 2)) / 2 + 1 := by omega
            have hmod : (k - base) % 2 = (k - (base + 2)) % 2 := by omega
            have hf'1 : f' (base + 1) = zval := by simp [f']
            have hany : (rest.take ((k - (base + 2)) / 2 + 1)).any f' =
                (rest.take ((k - (base + 2)) / 2 + 1)).any f := by
              rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
              refine exists_congr fun v => and_congr_right fun hv => ?_
              have hv_in : v ∈ rest := List.mem_of_mem_take hv
              have hv_lt : v < base := hdisj v (List.mem_cons_of_mem _ hv_in)
              simp [f', show v ≠ base by omega, show v ≠ base + 1 by omega]
            dsimp only [eval]
            rw [if_pos h1, if_pos hk2]
            rw [hdiv, hmod, hf'1, hany, List.take_succ_cons, List.any_cons]
            simp only [zval, Bool.or_assoc]
          · have h1 : ¬ (base ≤ k ∧ k < base + 2 * (u :: rest).length) := by simp; omega
            dsimp only [eval]
            rw [if_neg h1, if_neg hk2]
            simp [f', hk0, hk1]
    simp only [chainAux, List.mem_cons] at he
    rcases he with rfl | rfl | hrest
    · have h1 : eval acc = f acc := by rw [heval_eq]; simp [f', show acc ≠ base by omega,
        show acc ≠ base + 1 by omega, show ¬ base + 2 ≤ acc by omega]
      have h2 : eval u = f u := by rw [heval_eq]; simp [f', show u ≠ base by omega,
        show u ≠ base + 1 by omega, show ¬ base + 2 ≤ u by omega]
      have h3 : eval base = yval := by rw [heval_eq]; simp [f', show ¬ base + 2 ≤ base by omega]
      simp only [List.filter_cons] at hsum
      dsimp only [oneOf3, yval, zval] at *
      rw [h1, h2, h3]
      cases ha : f acc <;> cases hbu : f u <;> (rw [ha, hbu] at hsum; simp at hsum ⊢; try omega)
    · have h1 : eval base = yval := by rw [heval_eq]; simp [f', show ¬ base + 2 ≤ base by omega]
      have h2 : eval (base + 1) = zval := by rw [heval_eq]; simp [f', show ¬ base + 2 ≤ base + 1 by omega]
      have h3 : eval 0 = false := by rw [heval_eq]; simp [f', hf0, show (0 : ℕ) ≠ base by omega,
        show ¬ base + 2 ≤ 0 by omega]
      rw [h1, h2, h3]
      dsimp only [oneOf3, yval, zval]
      cases f acc <;> cases f u <;> simp
    · have hf'0 : f' 0 = false := by simp [f', hf0, show (0 : ℕ) ≠ base by omega]
      have hdisj' : ∀ v ∈ rest, v < base + 2 := fun v hv => by have := hdisj v (List.mem_cons_of_mem _ hv); omega
      have hfilt : (rest.filter fun v => f' v) = (rest.filter fun v => f v) := by
        apply List.filter_congr
        intro v hv
        have hv_lt : v < base := hdisj v (List.mem_cons_of_mem _ hv)
        simp [f', show v ≠ base by omega, show v ≠ base + 1 by omega]
      have hsum' : (if f' (base + 1) then 1 else 0) + (rest.filter fun v => f' v).length = 1 := by
        rw [hfilt]
        have hf'1 : f' (base + 1) = zval := by simp [f']
        rw [hf'1]
        simp only [List.filter_cons] at hsum
        dsimp only [zval]
        rcases Bool.eq_false_or_eq_true (f acc) with ha | ha <;>
          rcases Bool.eq_false_or_eq_true (f u) with hbu | hbu <;>
          (simp [ha, hbu] at hsum ⊢; try omega)
      have hih := ih (base + 1) (base + 2) f' hf'0 hdisj' (by omega) hsum' e hrest
      rwa [heval_eq e.1, heval_eq e.2.1, heval_eq e.2.2]

private lemma x3c_to_pos1in3_spec (p : List Bool × List (ℕ × ℕ × ℕ)) :
    let m := p.1.length
    let sets := p.2
    let n := sets.length
    let inSet (e : ℕ × ℕ × ℕ) (x : ℕ) : Bool :=
      decide (x = e.1) || decide (x = e.2.1) || decide (x = e.2.2)
    let chainAux : List ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) :=
      List.rec (fun acc _ => [(acc, 0, 0)])
        (fun u _ rec acc base => (acc, u, base) :: (base, base + 1, 0) :: rec (base + 1) (base + 2))
    let N := 2 + n + 2 * n * m
    let encE : List (ℕ × ℕ × ℕ) :=
      (0, 0, 1) ::
      ((List.range m).flatMap fun x =>
        let Lx := ((List.range n).filter fun i =>
          match sets[i]? with | none => false | some e => inSet e x).map (· + 2)
        chainAux Lx 0 (2 + n + 2 * n * x))
    let validX3C := fun (a : List Bool) =>
      a.length = n ∧
      ∀ x < m, ((List.range n).filter fun i =>
        a[i]?.getD false && match sets[i]? with | none => false | some e => inSet e x).length = 1
    let valid1in3 := fun (a : List Bool) =>
      a.length = (List.replicate N false).length ∧
      ∀ e ∈ encE, e.1 < (List.replicate N false).length →
        e.2.1 < (List.replicate N false).length → e.2.2 < (List.replicate N false).length →
        ((a[e.1]?.getD false = true ∧ a[e.2.1]?.getD false = false ∧ a[e.2.2]?.getD false = false) ∨
         (a[e.1]?.getD false = false ∧ a[e.2.1]?.getD false = true ∧ a[e.2.2]?.getD false = false) ∨
         (a[e.1]?.getD false = false ∧ a[e.2.1]?.getD false = false ∧ a[e.2.2]?.getD false = true))
    ((∃ a, validX3C a) → ∃ b, valid1in3 b) ∧
    (∀ b, valid1in3 b → validX3C ((List.range n).map fun i => b[i + 2]?.getD false)) := by
  intro m sets n inSet chainAux N encE validX3C valid1in3
  let LxOf (x : ℕ) : List ℕ :=
    ((List.range n).filter fun i =>
      match sets[i]? with | none => false | some e => inSet e x).map (· + 2)
  have hLx_len : ∀ x, (LxOf x).length ≤ n := by
    intro x
    simp only [LxOf, List.length_map]
    exact le_trans (List.length_filter_le _ _) (by simp)
  have hLx_lt : ∀ x u, u ∈ LxOf x → u < 2 + n := by
    intro x u hu
    rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩
    have hin : i < n := List.mem_range.mp (List.mem_filter.mp hi).1
    omega
  constructor
  · rintro ⟨a, halen, hacov⟩
    let baseF (k : ℕ) : Bool :=
      if k = 0 then false else if k = 1 then true else a[k - 2]?.getD false
    let fullF (k : ℕ) : Bool :=
      if k < 2 + n then baseF k
      else if n = 0 then false
      else
        let x := (k - (2 + n)) / (2 * n)
        let rem := (k - (2 + n)) % (2 * n)
        let Lx := LxOf x
        if rem < 2 * Lx.length then
          let s := rem / 2
          let pref := (Lx.take (s + 1)).any baseF
          if rem % 2 = 0 then !pref else pref
        else false
    let b : List Bool := (List.range N).map fullF
    have hb_len : b.length = (List.replicate N false).length := by simp [b]
    have hb_get : ∀ k < N, b[k]?.getD false = fullF k := by
      intro k hk; simp [b, List.getElem?_range hk]
    refine ⟨b, hb_len, ?_⟩
    intro e he h1 h2 h3
    rw [List.length_replicate] at h1 h2 h3
    rw [hb_get e.1 h1, hb_get e.2.1 h2, hb_get e.2.2 h3]
    rcases List.mem_cons.mp he with rfl | hrest
    · simp [fullF, baseF, show (0 : ℕ) < 2 + n by omega, show (1 : ℕ) < 2 + n by omega]
    · rcases List.mem_flatMap.mp hrest with ⟨x, hx, hex⟩
      have hxm : x < m := List.mem_range.mp hx
      have hbase_eq : ∀ k, k < 2 + n → fullF k = baseF k := by
        intro k hk; simp [fullF, hk]
      have hLx_sum : (if baseF 0 then 1 else 0) + ((LxOf x).filter fun u => baseF u).length = 1 := by
        have hbf0 : baseF 0 = false := rfl
        rw [hbf0]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add, LxOf, List.filter_map, List.length_map]
        have hfilt : ((List.range n).filter fun i =>
            match sets[i]? with | none => false | some e => inSet e x).filter
            (fun i => baseF (i + 2)) =
            ((List.range n).filter fun i =>
              a[i]?.getD false && match sets[i]? with | none => false | some e => inSet e x) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro i _
          have hb2 : baseF (i + 2) = a[i]?.getD false := by simp [baseF]
          rw [hb2, Bool.and_comm]
        change (List.filter (fun i => baseF (i + 2)) _).length = 1
        rw [hfilt]
        exact hacov x hxm
      have hcomp := chain_complete_aux (LxOf x) 0 (2 + n + 2 * n * x) baseF rfl
        (fun u hu => by have := hLx_lt x u hu; omega) (by omega) hLx_sum e hex
      have hfull_eq_eval : ∀ k, k < N →
          (k < 2 + n ∨ (2 + n + 2 * n * x ≤ k ∧ k < 2 + n + 2 * n * x + 2 * (LxOf x).length)) →
          fullF k =
            (if 2 + n + 2 * n * x ≤ k ∧ k < 2 + n + 2 * n * x + 2 * (LxOf x).length then
              let s := (k - (2 + n + 2 * n * x)) / 2
              let pref := baseF 0 || ((LxOf x).take (s + 1)).any baseF
              if (k - (2 + n + 2 * n * x)) % 2 = 0 then !pref else pref
            else baseF k) := by
        intro k hk hloc
        rcases hloc with hsmall | hin
        · have hnot : ¬ (2 + n + 2 * n * x ≤ k ∧ k < 2 + n + 2 * n * x + 2 * (LxOf x).length) := by omega
          simp [fullF, hsmall, hnot]
        · have hn0 : n ≠ 0 := by
            intro hn0
            have := hLx_len x
            omega
          have hnot : ¬ k < 2 + n := by omega
          have hlen_x : (LxOf x).length ≤ n := hLx_len x
          have hrem : k - (2 + n + 2 * n * x) < 2 * (LxOf x).length := by omega
          have hrem_lt : k - (2 + n + 2 * n * x) < 2 * n := by omega
          have hsplit : k - (2 + n) = (k - (2 + n + 2 * n * x)) + 2 * n * x := by omega
          have hdiv : (k - (2 + n)) / (2 * n) = x := by
            rw [hsplit, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hrem_lt, zero_add]
          have hmod : (k - (2 + n)) % (2 * n) = k - (2 + n + 2 * n * x) := by
            rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
          dsimp only [fullF]
          rw [if_neg hnot, if_neg hn0]
          rw [hdiv, hmod, if_pos hrem, if_pos hin]
          simp [baseF]
      have hcoord_loc : ∀ c ∈ chainAux (LxOf x) 0 (2 + n + 2 * n * x),
          ∀ v, (v = c.1 ∨ v = c.2.1 ∨ v = c.2.2) →
            v < 2 + n ∨ (2 + n + 2 * n * x ≤ v ∧ v < 2 + n + 2 * n * x + 2 * (LxOf x).length) := by
        have hgen : ∀ (vs : List ℕ) (acc base : ℕ),
            (∀ u ∈ vs, u < 2 + n) →
            (acc < 2 + n ∨ (2 + n + 2 * n * x ≤ acc ∧ acc < base)) →
            2 + n + 2 * n * x ≤ base →
            ∀ c ∈ chainAux vs acc base, ∀ v, (v = c.1 ∨ v = c.2.1 ∨ v = c.2.2) →
              v < 2 + n ∨ (2 + n + 2 * n * x ≤ v ∧ v < base + 2 * vs.length) := by
          intro vs
          induction vs with
          | nil =>
            intro acc base _ hacc _ c hc v hv
            simp only [chainAux, List.mem_singleton] at hc
            subst hc
            rcases hv with rfl | rfl | rfl
            · rcases hacc with h | h
              · left; exact h
              · right; omega
            · left; dsimp only; omega
            · left; dsimp only; omega
          | cons u rest ih =>
            intro acc base huv hacc hbase c hc v hv
            simp only [chainAux, List.mem_cons] at hc
            rcases hc with rfl | rfl | hr
            · rcases hv with hv | hv | hv
              · rw [hv]; rcases hacc with h | h
                · left; exact h
                · right; simp; omega
              · rw [hv]; left; exact huv u List.mem_cons_self
              · rw [hv]; right; simp; omega
            · rcases hv with hv | hv | hv
              · rw [hv]; right; simp; omega
              · rw [hv]; right; simp; omega
              · rw [hv]; left; dsimp only; omega
            · have hrec := ih (base + 1) (base + 2)
                (fun w hw => huv w (List.mem_cons_of_mem _ hw))
                (Or.inr ⟨by omega, by omega⟩) (by omega) c hr v hv
              rcases hrec with h | h
              · left; exact h
              · right; simp; omega
        exact hgen (LxOf x) 0 (2 + n + 2 * n * x) (hLx_lt x) (Or.inl (by omega)) le_rfl
      rw [hfull_eq_eval e.1 h1 (hcoord_loc e hex e.1 (Or.inl rfl)),
          hfull_eq_eval e.2.1 h2 (hcoord_loc e hex e.2.1 (Or.inr (Or.inl rfl))),
          hfull_eq_eval e.2.2 h3 (hcoord_loc e hex e.2.2 (Or.inr (Or.inr rfl)))]
      exact hcomp
  · intro b ⟨hblen, hb1⟩
    rw [List.length_replicate] at hblen hb1
    have h0N : 0 < N := by omega
    have h1N : 1 < N := by omega
    have h001 := hb1 (0, 0, 1) List.mem_cons_self h0N h0N h1N
    have hb0 : b[0]?.getD false = false := by
      cases h : b[0]?.getD false <;> simp [h] at h001 ⊢
    refine ⟨by simp, ?_⟩
    intro x hxm
    have hbase_le : 2 + n + 2 * n * x + 2 * (LxOf x).length ≤ N := by
      have hlen_x : (LxOf x).length ≤ n := hLx_len x
      have hxm1 : x + 1 ≤ m := hxm
      have hmul : 2 * n * (x + 1) ≤ 2 * n * m := Nat.mul_le_mul_left (2 * n) hxm1
      dsimp only [N]
      nlinarith
    have hsat_x : ∀ e ∈ chainAux (LxOf x) 0 (2 + n + 2 * n * x),
        e.1 < N → e.2.1 < N → e.2.2 < N →
        ((b[e.1]?.getD false = true ∧ b[e.2.1]?.getD false = false ∧ b[e.2.2]?.getD false = false) ∨
         (b[e.1]?.getD false = false ∧ b[e.2.1]?.getD false = true ∧ b[e.2.2]?.getD false = false) ∨
         (b[e.1]?.getD false = false ∧ b[e.2.1]?.getD false = false ∧ b[e.2.2]?.getD false = true)) :=
      fun e he => hb1 e (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x, List.mem_range.mpr hxm, he⟩))
    have hsnd := chain_sound_aux N b hb0 (LxOf x) 0 (2 + n + 2 * n * x) h0N hbase_le
      (fun u hu => by have := hLx_lt x u hu; omega) hsat_x
    rw [hb0] at hsnd
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add, LxOf, List.filter_map, List.length_map] at hsnd
    have hfilt_eq :
        ((List.range n).filter fun i =>
          (((List.range n).map fun j => b[j + 2]?.getD false)[i]?.getD false) &&
            match sets[i]? with | none => false | some e => inSet e x) =
        (((List.range n).filter fun i =>
          match sets[i]? with | none => false | some e => inSet e x).filter fun i =>
            b[i + 2]?.getD false) := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro i hi
      have hin : i < n := List.mem_range.mp hi
      simp [List.getElem?_range hin]
    rw [hfilt_eq]
    exact hsnd

/-- Search Exact Cover by 3-Sets (X3C, Karp 1972) is not in `P`: no polynomial-time algorithm
selects a subcollection covering every ground element `x < p.1.length` exactly once on every
coverable instance `p = (elems, sets) : List Bool × List (ℕ × ℕ × ℕ)`. -/
def H1 : Prop :=
  let inSet := fun (e : ℕ × ℕ × ℕ) (x : ℕ) =>
    decide (x = e.1) || decide (x = e.2.1) || decide (x = e.2.2)
  let validX3C := fun (m : ℕ) (sets : List (ℕ × ℕ × ℕ)) (a : List Bool) =>
    a.length = sets.length ∧
    ∀ x < m, ((List.range sets.length).filter fun i =>
      a[i]?.getD false && match sets[i]? with | none => false | some e => inSet e x).length = 1
  ¬ ∃ C : List Bool × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime C ∧
    ∀ p : List Bool × List (ℕ × ℕ × ℕ),
      (∃ a : List Bool, validX3C p.1.length p.2 a) → validX3C p.1.length p.2 (C p)

/-- Polynomial-time computability of the Karp (1972) X3C → Positive 1-in-3 SAT prefix-sum
compiler sending `(elems, sets)` to `2 + n + 2 * n * m` variables and `1-in-k` chains. -/
def H2 : Prop :=
  let inSet := fun (e : ℕ × ℕ × ℕ) (x : ℕ) =>
    decide (x = e.1) || decide (x = e.2.1) || decide (x = e.2.2)
  let chainAux : List ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) :=
    List.rec (fun acc _ => [(acc, 0, 0)])
      (fun u _ rec acc base => (acc, u, base) :: (base, base + 1, 0) :: rec (base + 1) (base + 2))
  IsPolyTime (fun p : List Bool × List (ℕ × ℕ × ℕ) =>
    let m := p.1.length
    let n := p.2.length
    (List.replicate (2 + n + 2 * n * m) false,
     (0, 0, 1) ::
     ((List.range m).flatMap fun x =>
       let Lx := ((List.range n).filter fun i =>
         match p.2[i]? with | none => false | some e => inSet e x).map (· + 2)
       chainAux Lx 0 (2 + n + 2 * n * x))))

/-- Polynomial-time closure of composing any poly-time Search Positive 1-in-3 SAT solver with a
poly-time compiler and extracting the `n`-bit X3C set-selection vector from indices `2 .. n+1`. -/
def H3 : Prop :=
  ∀ (S : List Bool × List (ℕ × ℕ × ℕ) → List Bool)
    (enc : List Bool × List (ℕ × ℕ × ℕ) → List Bool × List (ℕ × ℕ × ℕ)),
    IsPolyTime S → IsPolyTime enc →
    IsPolyTime (fun p : List Bool × List (ℕ × ℕ × ℕ) =>
      let b := S (enc p)
      (List.range p.2.length).map fun i => b[i + 2]?.getD false)

theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3
  rintro ⟨S, hS, hS_spec⟩
  let inSet := fun (e : ℕ × ℕ × ℕ) (x : ℕ) =>
    decide (x = e.1) || decide (x = e.2.1) || decide (x = e.2.2)
  let chainAux : List ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) :=
    List.rec (fun acc _ => [(acc, 0, 0)])
      (fun u _ rec acc base => (acc, u, base) :: (base, base + 1, 0) :: rec (base + 1) (base + 2))
  let enc : List Bool × List (ℕ × ℕ × ℕ) → List Bool × List (ℕ × ℕ × ℕ) := fun p =>
    let m := p.1.length
    let n := p.2.length
    (List.replicate (2 + n + 2 * n * m) false,
     (0, 0, 1) ::
     ((List.range m).flatMap fun x =>
       let Lx := ((List.range n).filter fun i =>
         match p.2[i]? with | none => false | some e => inSet e x).map (· + 2)
       chainAux Lx 0 (2 + n + 2 * n * x)))
  apply h1
  refine ⟨fun p =>
    let b := S (enc p)
    (List.range p.2.length).map fun i => b[i + 2]?.getD false,
    h3 S enc hS h2, fun p hp => ?_⟩
  obtain ⟨hcomp, hsound⟩ := x3c_to_pos1in3_spec p
  exact hsound (S (enc p)) (hS_spec (enc p) (hcomp hp))

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R1_H1_R1

