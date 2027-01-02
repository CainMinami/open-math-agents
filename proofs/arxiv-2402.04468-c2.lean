import OMAStatements.S_arxiv_2402_04468_c2
import Mathlib

/-!
Proof of arxiv-2402.04468-c2.
Source of the argument: for the cycle property and the null-homologous square, the explicit cobounding 3-chain
`D ∘ c_Δ^k` of Justin Beck, Andrey Losev and Pavel Mnev, Proposition 5.3 of https://arxiv.org/abs/2402.04468.
The nontriviality of the cycle is proved by our own argument: the state sum over `ℤ/2`-labellings of the edges in which
a triangle requires its labels to sum to zero and a single square requires all four labels to be 1 (the cyclic
3-cocycle of `ℤ/2`) is a 1-cocycle on the flip complex, and its value on `c_Δ^k` is 1.
-/

open OMA.S_arxiv_2402_04468_c2

namespace C2FlipProof

theorem mk_eq {k : ℕ} {α β : Gluing k} (e : α.D ≃ β.D) (h1 : ∀ d, e (α.next d) = β.next (e d))
    (h2 : ∀ d, e (α.glue d) = β.glue (e d)) (h3 : ∀ j, e (α.inn j) = β.inn j)
    (h4 : ∀ j, e (α.out j) = β.out j) : (⟦α⟧ : Cell k) = ⟦β⟧ :=
  Quotient.sound ⟨e, h1, h2, h3, h4⟩

theorem mk_eq' {k : ℕ} {D1 D2 : Type} {f1 : Finite D1} {f2 : Finite D2} {n1 g1 : D1 → D1}
    {n2 g2 : D2 → D2} {i1 o1 : ZMod k → D1} {i2 o2 : ZMod k → D2} (e : D1 ≃ D2)
    (h1 : ∀ d, e (n1 d) = n2 (e d)) (h2 : ∀ d, e (g1 d) = g2 (e d)) (h3 : ∀ j, e (i1 j) = i2 j)
    (h4 : ∀ j, e (o1 j) = o2 j) :
    (⟦⟨D1, f1, n1, g1, i1, o1⟩⟧ : Cell k) = ⟦⟨D2, f2, n2, g2, i2, o2⟩⟧ :=
  Quotient.sound ⟨e, h1, h2, h3, h4⟩

theorem diag_symm {k : ℕ} {α : Gluing k} {d e : α.D} (h : α.IsDiagonal d e) : α.IsDiagonal e d :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2, h.2.2.2.1⟩

theorem iter_map {k : ℕ} {α β : Gluing k} (e : α.D ≃ β.D) (h1 : ∀ d, e (α.next d) = β.next (e d))
    (m : ℕ) (d : α.D) : e (α.next^[m] d) = β.next^[m] (e d) := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, h1]

theorem diag_map {k : ℕ} {α β : Gluing k} (e : α.D ≃ β.D) (h1 : ∀ d, e (α.next d) = β.next (e d))
    {d d' : α.D} (h : α.IsDiagonal d d') : β.IsDiagonal (e d) (e d') := by
  obtain ⟨⟨m, hm⟩, ⟨m', hm'⟩, h3, h4, h5⟩ := h
  refine ⟨⟨m, by rw [← iter_map e h1, hm]⟩, ⟨m', by rw [← iter_map e h1, hm']⟩, ?_, ?_, ?_⟩
  · simpa using h3
  · rw [← h1]; simpa using h4
  · rw [← h1]; simpa using h5

theorem cut_swap {k : ℕ} (α : Gluing k) {d e : α.D} (h : d ≠ e) :
    (⟦α.cut d e⟧ : Cell k) = ⟦α.cut e d⟧ := by
  unfold Gluing.cut
  refine mk_eq' (Equiv.sumCongr (Equiv.refl _) Equiv.boolNot) ?_ ?_ ?_ ?_
  · rintro (a | b)
    · simp only [Gluing.cut, Sum.elim_inl, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
      by_cases h1 : α.next a = d
      · have h2 : α.next a ≠ e := fun h' => h (h1.symm.trans h')
        simp [h1, h]
      · by_cases h2 : α.next a = e
        · simp [h2, h.symm]
        · simp [h1, h2]
    · cases b <;> simp
  · rintro (a | b)
    · rfl
    · cases b <;> rfl
  · intro j; rfl
  · intro j; rfl

theorem cut_map {k : ℕ} {α β : Gluing k} (e : α.D ≃ β.D) (h1 : ∀ d, e (α.next d) = β.next (e d))
    (h2 : ∀ d, e (α.glue d) = β.glue (e d)) (h3 : ∀ j, e (α.inn j) = β.inn j)
    (h4 : ∀ j, e (α.out j) = β.out j) (d d' : α.D) :
    (⟦α.cut d d'⟧ : Cell k) = ⟦β.cut (e d) (e d')⟧ := by
  unfold Gluing.cut
  refine mk_eq' (Equiv.sumCongr e (Equiv.refl _)) ?_ ?_ ?_ ?_
  · rintro (a | b)
    · simp only [Gluing.cut, Sum.elim_inl, Equiv.sumCongr_apply, Sum.map_inl]
      by_cases h1' : α.next a = d
      · simp [h1', ← h1]
      · by_cases h2' : α.next a = d'
        · have : d' ≠ d := fun h' => h1' (h2'.trans h')
          simp [h2', this, ← h1]
        · simp [h1', h2', ← h1]
    · cases b <;> simp
  · rintro (a | b)
    · simp [Gluing.cut, h2]
    · cases b <;> rfl
  · intro j; simp [Gluing.cut, h3]
  · intro j; simp [Gluing.cut, h4]

theorem cut_out {k : ℕ} (α : Gluing k) {d e : α.D} (h : d ≠ e) :
    (⟦α.cut (Quot.out s(d, e)).1 (Quot.out s(d, e)).2⟧ : Cell k) = ⟦α.cut d e⟧ := by
  have : s((Quot.out s(d, e)).1, (Quot.out s(d, e)).2) = s(d, e) := Quot.out_eq s(d, e)
  rcases Sym2.eq_iff.1 this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; exact (cut_swap α h).symm

/-- the set of diagonals -/
def diags {k : ℕ} (α : Gluing k) : Set (Sym2 α.D) := {z | ∃ d e, z = s(d, e) ∧ α.IsDiagonal d e}

noncomputable def face {k : ℕ} (α : Gluing k) (z : Sym2 α.D) : Chain k :=
  Finsupp.single (⟦α.cut (Quot.out z).1 (Quot.out z).2⟧ : Cell k) 1

theorem face_mk {k : ℕ} (α : Gluing k) {d e : α.D} (h : d ≠ e) :
    face α s(d, e) = Finsupp.single (⟦α.cut d e⟧ : Cell k) 1 := by
  rw [face, cut_out α h]

theorem boundary_mk {k : ℕ} (α : Gluing k) :
    boundary k (Finsupp.single ⟦α⟧ 1) = ∑ᶠ z ∈ diags α, face α z := by
  rw [boundary, Finsupp.linearCombination_single, one_smul]
  obtain ⟨e, h1, h2, h3, h4⟩ : (⟦α⟧ : Cell k).out ≈ α := Quotient.mk_out α
  refine finsum_mem_eq_of_bijOn (Sym2.map e) ⟨?_, ?_, ?_⟩ ?_
  · rintro z ⟨d, d', rfl, h⟩
    exact ⟨e d, e d', by simp, diag_map e h1 h⟩
  · exact (Sym2.map.injective e.injective).injOn
  · rintro z ⟨d, d', rfl, h⟩
    refine ⟨s(e.symm d, e.symm d'), ⟨e.symm d, e.symm d', rfl, ?_⟩, by simp⟩
    exact diag_map e.symm (fun x => by rw [Equiv.symm_apply_eq, h1, Equiv.apply_symm_apply]) h
  · rintro z ⟨d, d', rfl, h⟩
    have hne := h.2.2.1
    rw [cut_out _ hne, Sym2.map_mk, face_mk _ (by simpa using hne), cut_map e h1 h2 h3 h4]

/-- boundary through an explicit list of diagonals -/
theorem boundary_param {k : ℕ} (α : Gluing k) {ι : Type} [Fintype ι] (d e : ι → α.D)
    (hd : ∀ i, α.IsDiagonal (d i) (e i)) (hinj : Function.Injective fun i => s(d i, e i))
    (hsurj : ∀ a b, α.IsDiagonal a b → ∃ i, s(d i, e i) = s(a, b)) :
    boundary k (Finsupp.single ⟦α⟧ 1) = ∑ i, Finsupp.single (⟦α.cut (d i) (e i)⟧ : Cell k) 1 := by
  rw [boundary_mk]
  have : diags α = Set.range fun i => s(d i, e i) := by
    ext z
    constructor
    · rintro ⟨a, b, rfl, h⟩; exact hsurj a b h
    · rintro ⟨i, rfl⟩; exact ⟨_, _, rfl, hd i⟩
  rw [this, finsum_mem_range hinj, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun i _ => face_mk _ (hd i).2.2.1

theorem stack_congr {k : ℕ} {α α' β β' : Gluing k} (h : α ≈ α') (h' : β ≈ β') :
    (⟦α.stack β⟧ : Cell k) = ⟦α'.stack β'⟧ := by
  classical
  obtain ⟨e, h1, h2, h3, h4⟩ := h
  obtain ⟨f, g1, g2, g3, g4⟩ := h'
  unfold Gluing.stack
  refine mk_eq' (Equiv.sumCongr e f) ?_ ?_ ?_ ?_
  · rintro (a | a) <;> simp [Gluing.stack, h1, g1]
  · rintro (a | a)
    · have hp : (fun j => α'.inn j = e a) = fun j => α.inn j = a := by
        funext j; rw [← h3]; simp
      simp only [Gluing.stack, Sum.elim_inl, Equiv.sumCongr_apply, Sum.map_inl]
      by_cases hh : ∃ j, α.inn j = a
      · have hh' : ∃ j, α'.inn j = e a := by rw [hp]; exact hh
        rw [dif_pos hh, dif_pos hh']
        have : hh'.choose = hh.choose := by congr 1
        rw [this]; simp [g4]
      · have hh' : ¬ ∃ j, α'.inn j = e a := by rw [hp]; exact hh
        rw [dif_neg hh, dif_neg hh']; simp [h2]
    · have hp : (fun j => β'.out j = f a) = fun j => β.out j = a := by
        funext j; rw [← g4]; simp
      simp only [Gluing.stack, Sum.elim_inr, Equiv.sumCongr_apply, Sum.map_inr]
      by_cases hh : ∃ j, β.out j = a
      · have hh' : ∃ j, β'.out j = f a := by rw [hp]; exact hh
        rw [dif_pos hh, dif_pos hh']
        have : hh'.choose = hh.choose := by congr 1
        rw [this]; simp [h3]
      · have hh' : ¬ ∃ j, β'.out j = f a := by rw [hp]; exact hh
        rw [dif_neg hh, dif_neg hh']; simp [g2]
  · intro j; simp [Gluing.stack, g3]
  · intro j; simp [Gluing.stack, h4]

theorem stack_mk {k : ℕ} (α β : Gluing k) :
    stack (Finsupp.single ⟦α⟧ 1) (Finsupp.single ⟦β⟧ 1) = Finsupp.single (⟦α.stack β⟧ : Cell k) 1 := by
  rw [stack, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
    stack_congr (Quotient.mk_out α) (Quotient.mk_out β)]

noncomputable def stackL {k : ℕ} : Chain k →ₗ[ZMod 2] Chain k →ₗ[ZMod 2] Chain k :=
  LinearMap.mk₂ (ZMod 2) stack
    (fun a a' b => by simp [stack]) (fun c a b => by simp [stack])
    (fun a b b' => by
      simp only [stack, Finsupp.linearCombination_apply, map_add, Finsupp.sum, smul_add,
        Finset.sum_add_distrib]
      )
    (fun c a b => by
      simp only [stack, Finsupp.linearCombination_apply, map_smul, Finsupp.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      exact Finset.sum_congr rfl fun r _ => smul_comm _ _ _)

theorem stackL_apply {k : ℕ} (a b : Chain k) : stackL a b = stack a b := rfl

/-- the class of a strip as a chain -/
noncomputable def st {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) : Chain k :=
  Finsupp.single (⟦strip w i⟧ : Cell k) 1

theorem st_def {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) :
    Finsupp.single (⟦strip w i⟧ : Cell k) 1 = st w i := rfl

theorem strip_iter {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (m : ℕ) (a : (strip w i).D) :
    ((strip w i).next^[m] a).1 = (a.1.1, ((w a.1.1).next)^[m] a.1.2) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl

theorem fill_period (t : Filling) (s : Fin 6) : (t.next)^[12] s = s := by
  cases t <;> revert s <;> decide

theorem fill_mod (t : Filling) (s : Fin 6) (m : ℕ) : (t.next)^[m] s = (t.next)^[m % 12] s := by
  conv_lhs => rw [← Nat.mod_add_div m 12]
  rw [Function.iterate_add_apply]
  congr 1
  rw [Function.iterate_mul]
  have : (t.next)^[12] = id := funext (fill_period t)
  rw [this]; simp

theorem fill_diag (t : Filling) (s s' : Fin 6) (hs : s.val < 4 ∨ t ≠ .S)
    (h1 : ∃ m < 12, (t.next)^[m] s = s') (h2 : s ≠ s') (h3 : t.next s ≠ s') (h4 : t.next s' ≠ s) :
    t = .S ∧ ((s = 0 ∧ s' = 2) ∨ (s = 2 ∧ s' = 0) ∨ (s = 1 ∧ s' = 3) ∨ (s = 3 ∧ s' = 1)) := by
  cases t
  · exfalso; clear hs; revert s s'; decide
  · exfalso; clear hs; revert s s'; decide
  · have key : ∀ s s' : Fin 6, s.val < 4 → (∃ m < 12, (Filling.next .S)^[m] s = s') → s ≠ s' →
        Filling.next .S s ≠ s' → Filling.next .S s' ≠ s →
        ((s = 0 ∧ s' = 2) ∨ (s = 2 ∧ s' = 0) ∨ (s = 1 ∧ s' = 3) ∨ (s = 3 ∧ s' = 1)) := by decide
    exact ⟨rfl, key s s' (hs.resolve_right (by simp)) h1 h2 h3 h4⟩

theorem cut_strip {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (n : ZMod k) (hn : w n = .S)
    (t : Filling) (ht : t ≠ .S) (p q : Fin 6) (hp : p.val < 4) (hq : q.val < 4)
    (h1 : ∀ s : Fin 6, s.val < 4 → t.next s = if Filling.next .S s = p then 5 else
      if Filling.next .S s = q then 4 else Filling.next .S s)
    (h5 : t.next 5 = q) (h4 : t.next 4 = p) :
    (⟦(strip w i).cut ⟨(n, p), Or.inl hp⟩ ⟨(n, q), Or.inl hq⟩⟧ : Cell k) =
      ⟦strip (Function.update w n t) i⟧ := by
  have key : ∀ (m : ZMod k) (s : Fin 6), (s.val < 4 ∨ w m ≠ .S) → (s.val < 4 ∨ Function.update w n t m ≠ .S) := by
    intro m s h
    by_cases hm : m = n
    · subst hm; right; simpa using ht
    · simpa [Function.update_of_ne hm] using h
  let f : {p : ZMod k × Fin 6 // p.2.val < 4 ∨ w p.1 ≠ .S} ⊕ Bool →
      {p : ZMod k × Fin 6 // p.2.val < 4 ∨ Function.update w n t p.1 ≠ .S} :=
    Sum.elim (fun a => ⟨a.1, key _ _ a.2⟩)
      (fun b => ⟨(n, if b then 5 else 4), Or.inr (by simpa using ht)⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (⟨⟨m, s⟩, h⟩ | b) (⟨⟨m', s'⟩, h'⟩ | b') hh
      · simpa [f] using hh
      · exfalso
        simp only [f, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at hh
        obtain ⟨rfl, rfl⟩ := hh
        rcases h with h | h
        · cases b' <;> simp at h
        · exact h hn
      · exfalso
        simp only [f, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at hh
        obtain ⟨rfl, rfl⟩ := hh
        rcases h' with h | h
        · cases b <;> simp at h
        · exact h hn
      · simp only [f, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at hh
        cases b <;> cases b' <;> simp at hh ⊢
    · rintro ⟨⟨m, s⟩, h⟩
      by_cases hs : s.val < 4
      · exact ⟨Sum.inl ⟨(m, s), Or.inl hs⟩, rfl⟩
      · by_cases hm : m = n
        · subst hm
          have key2 : ∀ s : Fin 6, ¬ s.val < 4 → s = 4 ∨ s = 5 := by decide
          have := key2 s hs
          rcases this with rfl | rfl
          · exact ⟨Sum.inr false, by simp [f]⟩
          · exact ⟨Sum.inr true, by simp [f]⟩
        · refine ⟨Sum.inl ⟨(m, s), ?_⟩, rfl⟩
          simpa [Function.update_of_ne hm] using h
  unfold Gluing.cut strip
  refine mk_eq' (Equiv.ofBijective f hf) ?_ ?_ ?_ ?_
  · rintro (⟨⟨m, s⟩, h⟩ | b)
    · simp only [Sum.elim_inl, Equiv.ofBijective_apply, Subtype.mk.injEq, Prod.mk.injEq]
      by_cases hm : m = n
      · subst hm
        have hs : s.val < 4 := h.resolve_right (by simpa using hn)
        have := h1 s hs
        simp only [hn, true_and]
        by_cases e1 : Filling.next .S s = p
        · simp [e1, f, this]
        · by_cases e2 : Filling.next .S s = q
          · rw [if_neg e1, if_pos e2] at this
            have e3 : q ≠ p := fun h' => e1 (e2.trans h')
            simp [f, this, e2, e3]
          · simp [e1, e2, f, this, hn]
      · simp [hm, f]
    · cases b <;> simp [f, h5, h4]
  · rintro (⟨⟨m, s⟩, h⟩ | b)
    · simp [f]
    · cases b <;> simp [f]
  · intro j; simp [f]
  · intro j; simp [f]

theorem bd_strip {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (s : Finset (ZMod k))
    (hs : ∀ n, n ∈ s ↔ w n = .S) :
    boundary k (st w i) = ∑ n ∈ s, (st (Function.update w n .R) i + st (Function.update w n .L) i) := by
  have hw : ∀ n : s, w n.1 = .S := fun n => (hs _).1 n.2
  rw [st, boundary_param (strip w i) (ι := s × Bool)
    (fun x => if x.2 then ⟨(x.1.1, 0), Or.inl (by simp)⟩ else ⟨(x.1.1, 1), Or.inl (by simp)⟩)
    (fun x => if x.2 then ⟨(x.1.1, 2), Or.inl (by simp)⟩ else ⟨(x.1.1, 3), Or.inl (by simp)⟩)]
  · rw [Fintype.sum_prod_type, ← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Fintype.sum_bool]
    congr 1
    · rw [st]; congr 1
      exact cut_strip w i n.1 (hw n) .R (by simp) 0 2 (by simp) (by simp) (by decide) (by decide) (by decide)
    · rw [st]; congr 1
      exact cut_strip w i n.1 (hw n) .L (by simp) 1 3 (by simp) (by simp) (by decide) (by decide) (by decide)
  · rintro ⟨n, b⟩
    have h := hw n
    cases b
    · refine ⟨⟨2, Subtype.ext ?_⟩, ⟨2, Subtype.ext ?_⟩, ?_, ?_, ?_⟩
      · rw [strip_iter]
        show ((n.1, ((w n.1).next)^[2] 1) : ZMod k × Fin 6) = (n.1, 3)
        rw [h]; rfl
      · rw [strip_iter]
        show ((n.1, ((w n.1).next)^[2] 3) : ZMod k × Fin 6) = (n.1, 1)
        rw [h]; rfl
      · intro h'; simpa using congrArg (fun z => z.1.2) h'
      · intro h'; have := congrArg (fun z => z.1.2) h'
        simp [strip, h, Filling.next] at this
      · intro h'; have := congrArg (fun z => z.1.2) h'
        simp [strip, h, Filling.next] at this
    · refine ⟨⟨2, Subtype.ext ?_⟩, ⟨2, Subtype.ext ?_⟩, ?_, ?_, ?_⟩
      · rw [strip_iter]
        show ((n.1, ((w n.1).next)^[2] 0) : ZMod k × Fin 6) = (n.1, 2)
        rw [h]; rfl
      · rw [strip_iter]
        show ((n.1, ((w n.1).next)^[2] 2) : ZMod k × Fin 6) = (n.1, 0)
        rw [h]; rfl
      · intro h'; simpa using congrArg (fun z => z.1.2) h'
      · intro h'; have := congrArg (fun z => z.1.2) h'
        simp [strip, h, Filling.next] at this
      · intro h'; have := congrArg (fun z => z.1.2) h'
        simp [strip, h, Filling.next] at this
  · rintro ⟨n, b⟩ ⟨n', b'⟩ hh
    have hh := Sym2.eq_iff.1 hh
    rcases hh with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · have e3 : n.1 = n'.1 := by
        cases b <;> cases b' <;> exact congrArg (fun z => z.1.1) e1
      have e4 := congrArg (fun z => z.1.2) e1
      have e5 : b = b' := by cases b <;> cases b' <;> simp at e4 ⊢
      exact Prod.ext (Subtype.ext e3) e5
    · exfalso
      have e4 := congrArg (fun z => z.1.2) e1
      have e5 := congrArg (fun z => z.1.2) e2
      cases b <;> cases b' <;> simp at e4 e5
  · rintro ⟨⟨m, s1⟩, h1⟩ ⟨⟨m', s2⟩, h2⟩ ⟨⟨r, hr⟩, -, h3, h4, h5⟩
    have hr' : (m, ((w m).next)^[r] s1) = (m', s2) :=
      (strip_iter w i r ⟨(m, s1), h1⟩).symm.trans (congrArg Subtype.val hr)
    clear hr
    simp only [Prod.mk.injEq] at hr'
    obtain ⟨rfl, hr⟩ := hr'
    have := fill_diag (w m) s1 s2 h1 ⟨r % 12, Nat.mod_lt _ (by norm_num), by rw [← fill_mod, hr]⟩
      (fun h' => h3 (Subtype.ext (Prod.ext rfl h'))) (fun h' => h4 (Subtype.ext (by simp [strip, h'])))
      (fun h' => h5 (Subtype.ext (by simp [strip, h'])))
    obtain ⟨hS, h⟩ := this
    have hm : m ∈ s := (hs m).2 hS
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(⟨m, hm⟩, true), rfl⟩
    · exact ⟨(⟨m, hm⟩, true), Sym2.eq_swap⟩
    · exact ⟨(⟨m, hm⟩, false), rfl⟩
    · exact ⟨(⟨m, hm⟩, false), Sym2.eq_swap⟩

theorem stack_cut_left {k : ℕ} (α β : Gluing k) (d e : α.D) :
    (⟦(α.stack β).cut (Sum.inl d) (Sum.inl e)⟧ : Cell k) = ⟦(α.cut d e).stack β⟧ := by
  classical
  unfold Gluing.cut Gluing.stack
  refine mk_eq' ((Equiv.sumAssoc _ _ _).trans
    ((Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)) ?_ ?_ ?_ ?_
  · rintro ((a | a) | b)
    · by_cases h1 : α.next a = d
      · simp [h1]
      · by_cases h2 : α.next a = e
        · have : e ≠ d := fun h' => h1 (h2.trans h')
          simp [h2, this]
        · simp [h1, h2]
    · simp
    · cases b <;> simp
  · rintro ((a | a) | b)
    · have hp : (fun j => (Sum.inl (α.inn j) : α.D ⊕ Bool) = Sum.inl a) = fun j => α.inn j = a := by
        funext j; simp
      by_cases hh : ∃ j, α.inn j = a
      · have hh' : ∃ j, (Sum.inl (α.inn j) : α.D ⊕ Bool) = Sum.inl a := by rw [hp]; exact hh
        have : hh'.choose = hh.choose := by congr 1
        simp only [Equiv.trans_apply, Equiv.sumAssoc_apply_inl_inl, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.refl_apply, Equiv.sumAssoc_symm_apply_inl, Sum.elim_inl]
        rw [dif_pos hh, dif_pos hh', this]; simp
      · have hh' : ¬ ∃ j, (Sum.inl (α.inn j) : α.D ⊕ Bool) = Sum.inl a := by rw [hp]; exact hh
        simp only [Equiv.trans_apply, Equiv.sumAssoc_apply_inl_inl, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.refl_apply, Equiv.sumAssoc_symm_apply_inl, Sum.elim_inl]
        rw [dif_neg hh, dif_neg hh']; simp
    · by_cases hh : ∃ j, β.out j = a
      · simp [hh]
      · simp [hh]
    · cases b <;> simp
  · intro j; simp
  · intro j; simp

theorem stack_cut_right {k : ℕ} (α β : Gluing k) (d e : β.D) :
    (⟦(α.stack β).cut (Sum.inr d) (Sum.inr e)⟧ : Cell k) = ⟦α.stack (β.cut d e)⟧ := by
  classical
  unfold Gluing.cut Gluing.stack
  refine mk_eq' (Equiv.sumAssoc _ _ _) ?_ ?_ ?_ ?_
  · rintro ((a | a) | b)
    · simp
    · by_cases h1 : β.next a = d
      · simp [h1]
      · by_cases h2 : β.next a = e
        · have : e ≠ d := fun h' => h1 (h2.trans h')
          simp [h2, this]
        · simp [h1, h2]
    · cases b <;> simp
  · rintro ((a | a) | b)
    · by_cases hh : ∃ j, α.inn j = a
      · simp [hh]
      · simp [hh]
    · have hp : (fun j => (Sum.inl (β.out j) : β.D ⊕ Bool) = Sum.inl a) = fun j => β.out j = a := by
        funext j; simp
      by_cases hh : ∃ j, β.out j = a
      · have hh' : ∃ j, (Sum.inl (β.out j) : β.D ⊕ Bool) = Sum.inl a := by rw [hp]; exact hh
        have : hh'.choose = hh.choose := by congr 1
        simp only [Equiv.sumAssoc_apply_inl_inr, Sum.elim_inl, Sum.elim_inr]
        rw [dif_pos hh, dif_pos hh', this]; simp
      · have hh' : ¬ ∃ j, (Sum.inl (β.out j) : β.D ⊕ Bool) = Sum.inl a := by rw [hp]; exact hh
        simp only [Equiv.sumAssoc_apply_inl_inr, Sum.elim_inl, Sum.elim_inr]
        rw [dif_neg hh, dif_neg hh']; simp
    · cases b <;> simp
  · intro j; simp
  · intro j; simp

theorem stack_iter_left {k : ℕ} (α β : Gluing k) (m : ℕ) (d : α.D) :
    (α.stack β).next^[m] (Sum.inl d) = Sum.inl (α.next^[m] d) := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih => exact ih (α.next d)

theorem stack_iter_right {k : ℕ} (α β : Gluing k) (m : ℕ) (d : β.D) :
    (α.stack β).next^[m] (Sum.inr d) = Sum.inr (β.next^[m] d) := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih => exact ih (β.next d)

theorem stack_diag_left {k : ℕ} (α β : Gluing k) (d e : α.D) :
    (α.stack β).IsDiagonal (Sum.inl d) (Sum.inl e) ↔ α.IsDiagonal d e := by
  have h1 : ∀ x y : α.D, (α.stack β).next (Sum.inl x) ≠ Sum.inl y ↔ α.next x ≠ y := fun x y =>
    not_congr Sum.inl_injective.eq_iff
  unfold Gluing.IsDiagonal
  simp only [stack_iter_left]
  rw [h1, h1]
  have h2 : ∀ x y : α.D, (Sum.inl x : α.D ⊕ β.D) = Sum.inl y ↔ x = y := fun x y => Sum.inl_injective.eq_iff
  exact and_congr (exists_congr fun m => h2 _ _) (and_congr (exists_congr fun m => h2 _ _)
    (and_congr (not_congr (h2 _ _)) Iff.rfl))

theorem stack_diag_right {k : ℕ} (α β : Gluing k) (d e : β.D) :
    (α.stack β).IsDiagonal (Sum.inr d) (Sum.inr e) ↔ β.IsDiagonal d e := by
  have h1 : ∀ x y : β.D, (α.stack β).next (Sum.inr x) ≠ Sum.inr y ↔ β.next x ≠ y := fun x y =>
    not_congr Sum.inr_injective.eq_iff
  unfold Gluing.IsDiagonal
  simp only [stack_iter_right]
  rw [h1, h1]
  have h2 : ∀ x y : β.D, (Sum.inr x : α.D ⊕ β.D) = Sum.inr y ↔ x = y := fun x y => Sum.inr_injective.eq_iff
  exact and_congr (exists_congr fun m => h2 _ _) (and_congr (exists_congr fun m => h2 _ _)
    (and_congr (not_congr (h2 _ _)) Iff.rfl))

theorem bd_stack_cell {k : ℕ} (α β : Gluing k) :
    boundary k (Finsupp.single ⟦α.stack β⟧ 1) =
      stack (boundary k (Finsupp.single ⟦α⟧ 1)) (Finsupp.single ⟦β⟧ 1) +
      stack (Finsupp.single ⟦α⟧ 1) (boundary k (Finsupp.single ⟦β⟧ 1)) := by
  haveI := α.fin
  haveI := β.fin
  have hU : diags (α.stack β) = Sym2.map (Sum.inl : α.D → α.D ⊕ β.D) '' diags α ∪
      Sym2.map (Sum.inr : β.D → α.D ⊕ β.D) '' diags β := by
    ext z
    constructor
    · rintro ⟨d, e, rfl, h⟩
      obtain ⟨m, hm⟩ := h.1
      rcases d with d | d <;> rcases e with e | e
      · exact Or.inl ⟨s(d, e), ⟨d, e, rfl, (stack_diag_left α β d e).1 h⟩, rfl⟩
      · rw [stack_iter_left] at hm; exact absurd hm (by simp)
      · rw [stack_iter_right] at hm; exact absurd hm (by simp)
      · exact Or.inr ⟨s(d, e), ⟨d, e, rfl, (stack_diag_right α β d e).1 h⟩, rfl⟩
    · rintro (⟨_, ⟨d, e, rfl, h⟩, rfl⟩ | ⟨_, ⟨d, e, rfl, h⟩, rfl⟩)
      · exact ⟨_, _, rfl, (stack_diag_left α β d e).2 h⟩
      · exact ⟨_, _, rfl, (stack_diag_right α β d e).2 h⟩
  have hdis : Disjoint (Sym2.map (Sum.inl : α.D → α.D ⊕ β.D) '' diags α)
      (Sym2.map (Sum.inr : β.D → α.D ⊕ β.D) '' diags β) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨d, e, rfl, h⟩, rfl⟩ ⟨_, ⟨d', e', rfl, h'⟩, hh⟩
    simp at hh
  rw [boundary_mk, boundary_mk, boundary_mk, hU]
  let F : Sym2 (α.D ⊕ β.D) → Chain k := fun z => face (α.stack β) z
  refine (finsum_mem_union (f := F) hdis (Set.toFinite _) (Set.toFinite _)).trans ?_
  rw [finsum_mem_image (Sym2.map.injective Sum.inl_injective).injOn,
    finsum_mem_image (Sym2.map.injective Sum.inr_injective).injOn]
  congr 1
  · have := ((stackL (k := k)).flip (Finsupp.single ⟦β⟧ 1)).toAddMonoidHom.map_finsum_mem
      (fun z => face α z) (Set.toFinite (diags α))
    refine Eq.trans ?_ this.symm
    refine finsum_mem_congr rfl ?_
    rintro _ ⟨d, e, rfl, h⟩
    have h1 : face (α.stack β) s(Sum.inl d, Sum.inl e) =
        Finsupp.single (⟦(α.stack β).cut (Sum.inl d) (Sum.inl e)⟧ : Cell k) 1 :=
      face_mk (α.stack β) (fun h' => h.2.2.1 (Sum.inl_injective h'))
    refine h1.trans ?_
    rw [stack_cut_left, ← stack_mk, face_mk α h.2.2.1]; rfl
  · have := ((stackL (k := k)) (Finsupp.single ⟦α⟧ 1)).toAddMonoidHom.map_finsum_mem
      (fun z => face β z) (Set.toFinite (diags β))
    refine Eq.trans ?_ this.symm
    refine finsum_mem_congr rfl ?_
    rintro _ ⟨d, e, rfl, h⟩
    have h1 : face (α.stack β) s(Sum.inr d, Sum.inr e) =
        Finsupp.single (⟦(α.stack β).cut (Sum.inr d) (Sum.inr e)⟧ : Cell k) 1 :=
      face_mk (α.stack β) (fun h' => h.2.2.1 (Sum.inr_injective h'))
    refine h1.trans ?_
    rw [stack_cut_right, ← stack_mk, face_mk β h.2.2.1]; rfl

theorem bd_stack {k : ℕ} (a b : Chain k) :
    boundary k (stackL a b) = stackL (boundary k a) b + stackL a (boundary k b) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a a' h h' => simp only [map_add, LinearMap.add_apply, h, h']; abel
  | single q x =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add b b' h h' => simp only [map_add, h, h']; abel
    | single r y =>
      obtain ⟨α, rfl⟩ := Quotient.exists_rep q
      obtain ⟨β, rfl⟩ := Quotient.exists_rep r
      have h1 : (Finsupp.single ⟦α⟧ x : Chain k) = x • Finsupp.single ⟦α⟧ 1 := by simp
      have h2 : (Finsupp.single ⟦β⟧ y : Chain k) = y • Finsupp.single ⟦β⟧ 1 := by simp
      rw [h1, h2]
      simp only [map_smul, LinearMap.smul_apply]
      rw [← smul_add, ← smul_add]
      congr 2
      rw [stackL_apply, stack_mk]
      exact bd_stack_cell α β

theorem add_self' {k : ℕ} (x : Chain k) : x + x = 0 := by
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  calc x + x = ((1 : ZMod 2) + 1) • x := by rw [add_smul, one_smul]
    _ = 0 := by rw [h, zero_smul]

theorem tele {k : ℕ} (g : ℕ → Chain k) (m : ℕ) :
    ∑ j ∈ Finset.range m, (g (j + 1) + g j) = g m + g 0 := by
  induction m with
  | zero => simp [add_self']
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    calc g m + g 0 + (g (m + 1) + g m) = g (m + 1) + g 0 + (g m + g m) := by abel
      _ = _ := by rw [add_self', add_zero]

/-- `R^j L^(k-j)` -/
def pw (k j : ℕ) (n : ZMod k) : Filling := if n.val < j then .R else .L

/-- `R^j L^(k-j)` with the first letter replaced by `S` -/
def sw (k j : ℕ) (n : ZMod k) : Filling := if n = 0 then .S else pw k j n

/-- `S R^j S L^(k-2-j)` -/
def dw (k j : ℕ) (n : ZMod k) : Filling := if n = 0 then .S else word k (j + 1) n

theorem val_eq {k : ℕ} [NeZero k] {j : ℕ} (hj : j < k) (n : ZMod k) : n.val = j ↔ n = (j : ZMod k) := by
  constructor
  · rintro rfl; simp
  · rintro rfl; exact ZMod.val_cast_of_lt hj

theorem bd_word {k : ℕ} [NeZero k] {j : ℕ} (hj : j < k) (i : ZMod k) :
    boundary k (st (word k j) i) = st (pw k (j + 1)) i + st (pw k j) i := by
  rw [bd_strip _ _ {(j : ZMod k)}, Finset.sum_singleton]
  · congr 2
    · funext n
      by_cases h : n = (j : ZMod k)
      · subst h; simp [pw, ZMod.val_cast_of_lt hj]
      · have : n.val ≠ j := fun h' => h ((val_eq hj n).1 h')
        rw [Function.update_of_ne h]
        simp only [word, pw]
        split_ifs <;> first | rfl | (exfalso; omega)
    · funext n
      by_cases h : n = (j : ZMod k)
      · subst h; simp [pw, ZMod.val_cast_of_lt hj]
      · have : n.val ≠ j := fun h' => h ((val_eq hj n).1 h')
        rw [Function.update_of_ne h]
        simp only [word, pw]
        split_ifs <;> first | rfl | (exfalso; omega)
  · intro n
    rw [Finset.mem_singleton, ← val_eq hj]
    simp only [word]
    split_ifs <;> simp <;> omega

theorem bd_dw {k : ℕ} [NeZero k] {j : ℕ} (hj : j + 1 < k) (i : ZMod k) :
    boundary k (st (dw k j) i) = (st (word k (j + 1)) i + st (fun n => word k j (n - 1)) i) +
      (st (sw k (j + 2)) i + st (sw k (j + 1)) i) := by
  have h0 : (0 : ZMod k) ≠ ((j + 1 : ℕ) : ZMod k) := by
    intro h
    have := (val_eq hj (0 : ZMod k)).2 h
    simp at this
  have hv : ∀ n : ZMod k, n = 0 ↔ n.val = 0 := fun n => (ZMod.val_eq_zero n).symm
  have hlt : ∀ n : ZMod k, n.val < k := fun n => ZMod.val_lt n
  have hsub : ∀ n : ZMod k, n ≠ 0 → (n - 1).val = n.val - 1 := by
    intro n hn
    have h1 : n.val ≠ 0 := fun h => hn ((hv n).2 h)
    have h2 : n - 1 = ((n.val - 1 : ℕ) : ZMod k) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]; simp
    rw [h2]; exact ZMod.val_cast_of_lt (by have := hlt n; omega)
  have hsub0 : ((0 : ZMod k) - 1).val = k - 1 := by
    have h2 : (0 : ZMod k) - 1 = ((k - 1 : ℕ) : ZMod k) := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [h2]; exact ZMod.val_cast_of_lt (by omega)
  rw [bd_strip _ _ {0, ((j + 1 : ℕ) : ZMod k)}, Finset.sum_pair h0]
  · congr 1
    · congr 2
      · funext n
        by_cases h : n = 0
        · subst h; simp [word]
        · rw [Function.update_of_ne h]; simp [dw, h]
      · funext n
        by_cases h : n = 0
        · subst h
          rw [Function.update_self]
          simp only [word, hsub0]
          rw [if_neg (by omega), if_neg (by omega)]
        · rw [Function.update_of_ne h]
          have h1 : n.val ≠ 0 := fun h' => h ((hv n).2 h')
          simp only [dw, if_neg h, word, hsub n h]
          split_ifs <;> first | rfl | (exfalso; omega)
    · congr 2
      · funext n
        by_cases h : n = ((j + 1 : ℕ) : ZMod k)
        · subst h
          rw [Function.update_self]
          simp only [sw, if_neg h0.symm, pw, ZMod.val_cast_of_lt hj]
          rw [if_pos (by omega)]
        · have h1 : n.val ≠ j + 1 := fun h' => h ((val_eq hj n).1 h')
          rw [Function.update_of_ne h]
          simp only [dw, sw, word, pw]
          split_ifs <;> first | rfl | (exfalso; omega)
      · funext n
        by_cases h : n = ((j + 1 : ℕ) : ZMod k)
        · subst h
          rw [Function.update_self]
          simp only [sw, if_neg h0.symm, pw, ZMod.val_cast_of_lt hj]
          rw [if_neg (by omega)]
        · have h1 : n.val ≠ j + 1 := fun h' => h ((val_eq hj n).1 h')
          rw [Function.update_of_ne h]
          simp only [dw, sw, word, pw]
          split_ifs <;> first | rfl | (exfalso; omega)
  · intro n
    rw [Finset.mem_insert, Finset.mem_singleton, ← val_eq hj, hv]
    simp only [dw, word, hv]
    by_cases a : n.val = 0
    · rw [if_pos a]; exact ⟨fun _ => rfl, fun _ => Or.inl a⟩
    · by_cases b : n.val = j + 1
      · rw [if_neg a, if_neg (by omega), if_pos b]; exact ⟨fun _ => rfl, fun _ => Or.inr b⟩
      · rw [if_neg a]
        constructor
        · rintro (h | h)
          · exact absurd h a
          · exact absurd h b
        · intro h
          exfalso
          split_ifs at h

/-- the chain `T_i 𝒜` -/
noncomputable def cA (k : ℕ) [NeZero k] (i : ZMod k) : Chain k := ∑ j ∈ Finset.range k, st (word k j) i

/-- the chain `T_i (T_1 𝒜 T_{-1})` -/
noncomputable def cA' (k : ℕ) [NeZero k] (i : ZMod k) : Chain k :=
  ∑ j ∈ Finset.range k, st (fun n => word k j (n - 1)) i

/-- the chain `T_i (∑_j [S R^(j-2) S L^(k-j)])` -/
noncomputable def cD (k : ℕ) [NeZero k] (i : ZMod k) : Chain k :=
  ∑ j ∈ Finset.range (k - 1), st (dw k j) i

theorem bd_cA (k : ℕ) [NeZero k] (i : ZMod k) :
    boundary k (cA k i) = st (pw k k) i + st (pw k 0) i := by
  rw [cA, map_sum, ← tele (fun j => st (pw k j) i)]
  exact Finset.sum_congr rfl fun j hj => bd_word (Finset.mem_range.1 hj) i

theorem bd_cD (k : ℕ) [NeZero k] (i : ZMod k) :
    boundary k (cD k i) = cA k i + cA' k i := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by have := NeZero.pos k; omega⟩
  rw [cD, map_sum, cA, cA', Finset.sum_range_succ', Finset.sum_range_succ _ K]
  have h1 : sw (K + 1) 1 = word (K + 1) 0 := by
    funext n
    have hv : n = 0 ↔ n.val = 0 := (ZMod.val_eq_zero n).symm
    simp only [sw, pw, word, hv]
    split_ifs <;> first | rfl | (exfalso; omega)
  have h2 : sw (K + 1) (K + 1) = fun n => word (K + 1) K (n - 1) := by
    funext n
    have hv : n = 0 ↔ n.val = 0 := (ZMod.val_eq_zero n).symm
    by_cases h : n = 0
    · subst h
      have h2 : (0 : ZMod (K + 1)) - 1 = ((K : ℕ) : ZMod (K + 1)) := by
        rw [eq_comm, eq_sub_iff_add_eq]
        exact_mod_cast ZMod.natCast_self (K + 1)
      have h3 : ((0 : ZMod (K + 1)) - 1).val = K := by rw [h2]; exact ZMod.val_cast_of_lt (by omega)
      simp [sw, word, h3]
    · have h1 : n.val ≠ 0 := fun h' => h (hv.2 h')
      have hlt := ZMod.val_lt n
      have h2 : n - 1 = ((n.val - 1 : ℕ) : ZMod (K + 1)) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]; simp
      have h3 : (n - 1).val = n.val - 1 := by rw [h2]; exact ZMod.val_cast_of_lt (by omega)
      simp only [sw, if_neg h, word, pw, h3]
      split_ifs <;> first | rfl | (exfalso; omega)
  have h3 := tele (fun j => st (sw (K + 1) (j + 1)) i) K
  simp only [zero_add] at h3
  rw [Nat.add_sub_cancel, ← h1, ← h2]
  calc ∑ j ∈ Finset.range K, boundary (K + 1) (st (dw (K + 1) j) i)
      = ∑ j ∈ Finset.range K, ((st (word (K + 1) (j + 1)) i + st (fun n => word (K + 1) j (n - 1)) i) +
        (st (sw (K + 1) (j + 2)) i + st (sw (K + 1) (j + 1)) i)) :=
        Finset.sum_congr rfl fun j hj => bd_dw (by have := Finset.mem_range.1 hj; omega) i
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h3]; abel

theorem shift_cell {k : ℕ} [NeZero k] (i : ZMod k) : st (pw k k) i = st (pw k 0) (i + 1) := by
  have e1 : pw k k = fun _ => .R := by funext n; simp [pw, ZMod.val_lt]
  have e2 : pw k 0 = fun _ => .L := by funext n; simp [pw]
  rw [e1, e2, st, st]
  congr 1
  unfold strip
  refine mk_eq' ⟨
    fun a => ⟨(![a.1.1, a.1.1, a.1.1 - 1, a.1.1 - 1, a.1.1, a.1.1 - 1] a.1.2, ![0, 5, 2, 4, 3, 1] a.1.2), Or.inr (by simp)⟩,
    fun a => ⟨(![a.1.1, a.1.1 + 1, a.1.1 + 1, a.1.1, a.1.1 + 1, a.1.1] a.1.2, ![0, 5, 2, 4, 3, 1] a.1.2), Or.inr (by simp)⟩,
    ?_, ?_⟩ ?_ ?_ ?_ ?_
  · rintro ⟨⟨n, s⟩, h⟩; apply Subtype.ext; fin_cases s <;> simp
  · rintro ⟨⟨n, s⟩, h⟩; apply Subtype.ext; fin_cases s <;> simp
  · rintro ⟨⟨n, s⟩, h⟩; apply Subtype.ext; fin_cases s <;> simp [Filling.next]
  · rintro ⟨⟨n, s⟩, h⟩; apply Subtype.ext; fin_cases s <;> simp
  · intro j; apply Subtype.ext; simp
  · intro j; apply Subtype.ext; simp; ring

theorem bvCycle_eq (k : ℕ) [NeZero k] : bvCycle k = ∑ i : ZMod k, cA k i := rfl

theorem bd_cycle (k : ℕ) [NeZero k] : boundary k (bvCycle k) = 0 := by
  rw [bvCycle_eq, map_sum]
  calc ∑ i : ZMod k, boundary k (cA k i) = ∑ i : ZMod k, (st (pw k 0) (i + 1) + st (pw k 0) i) :=
        Finset.sum_congr rfl fun i _ => by rw [bd_cA, shift_cell]
    _ = 0 := by
        have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) (fun i => st (pw k 0) i)
        simp only [Equiv.coe_addRight] at h
        rw [Finset.sum_add_distrib, h, add_self']

theorem strip_inn_choose {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (a : (strip w i).D)
    (h : ∃ j, (strip w i).inn j = a) : h.choose = a.1.1 :=
  congrArg (fun z => z.1.1) h.choose_spec

theorem strip_out_choose {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (a : (strip w i).D)
    (h : ∃ j, (strip w i).out j = a) : h.choose = a.1.1 + i := by
  have : h.choose - i = a.1.1 := congrArg (fun z => z.1.1) h.choose_spec
  rw [← this]; ring

theorem strip_inn_iff {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (a : (strip w i).D) :
    (∃ j, (strip w i).inn j = a) ↔ a.1.2 = 0 := by
  constructor
  · rintro ⟨j, rfl⟩; rfl
  · intro h; exact ⟨a.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩

theorem strip_out_iff {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (a : (strip w i).D) :
    (∃ j, (strip w i).out j = a) ↔ a.1.2 = 2 := by
  constructor
  · rintro ⟨j, rfl⟩; rfl
  · intro h
    refine ⟨a.1.1 + i, Subtype.ext (Prod.ext ?_ h.symm)⟩
    show a.1.1 + i - i = a.1.1
    ring

theorem stack_glue_inl {k : ℕ} [NeZero k] (w w' : ZMod k → Filling) (i i' : ZMod k) (a : (strip w i).D) :
    ((strip w i).stack (strip w' i')).glue (Sum.inl a) =
      if a.1.2 = 0 then Sum.inr ((strip w' i').out a.1.1) else Sum.inl ((strip w i).glue a) := by
  by_cases h : ∃ j, (strip w i).inn j = a
  · rw [if_pos ((strip_inn_iff w i a).1 h)]
    refine (dif_pos h).trans ?_
    rw [strip_inn_choose]
  · rw [if_neg (fun h' => h ((strip_inn_iff w i a).2 h'))]
    exact dif_neg h

theorem stack_glue_inr {k : ℕ} [NeZero k] (w w' : ZMod k → Filling) (i i' : ZMod k) (a : (strip w' i').D) :
    ((strip w i).stack (strip w' i')).glue (Sum.inr a) =
      if a.1.2 = 2 then Sum.inl ((strip w i).inn (a.1.1 + i')) else Sum.inr ((strip w' i').glue a) := by
  by_cases h : ∃ j, (strip w' i').out j = a
  · rw [if_pos ((strip_out_iff w' i' a).1 h)]
    refine (dif_pos h).trans ?_
    rw [strip_out_choose]
  · rw [if_neg (fun h' => h ((strip_out_iff w' i' a).2 h'))]
    exact dif_neg h

theorem stack_rot {k : ℕ} [NeZero k] (w w' : ZMod k → Filling) (i i' : ZMod k) :
    stackL (st (fun n => w (n - 1)) i) (st w' (i' + 1)) = stackL (st w (i + 1)) (st w' i') := by
  rw [stackL_apply, stackL_apply, st, st, st, st, stack_mk, stack_mk]
  congr 1
  let g : (strip (fun n => w (n - 1)) i).D ≃ (strip w (i + 1)).D :=
    ⟨fun a => ⟨(a.1.1 - 1, a.1.2), a.2⟩, fun a => ⟨(a.1.1 + 1, a.1.2), by
        have := a.2
        simpa using this⟩,
      fun a => Subtype.ext (by simp), fun a => Subtype.ext (by simp)⟩
  let e : (strip w' (i' + 1)).D ≃ (strip w' i').D := ⟨fun a => a, fun a => a, fun _ => rfl, fun _ => rfl⟩
  refine mk_eq (α := (strip (fun n => w (n - 1)) i).stack (strip w' (i' + 1)))
    (β := (strip w (i + 1)).stack (strip w' i')) (Equiv.sumCongr g e) ?_ ?_ ?_ ?_
  · rintro (a | a)
    · rfl
    · rfl
  · rintro (a | a)
    · rw [stack_glue_inl]
      refine Eq.trans ?_ (stack_glue_inl w w' (i + 1) i' (g a)).symm
      by_cases h : a.1.2 = 0
      · rw [if_pos h, if_pos (show (g a).1.2 = 0 from h)]
        show Sum.inr _ = Sum.inr _
        congr 1
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        show a.1.1 - (i' + 1) = a.1.1 - 1 - i'
        ring
      · rw [if_neg h, if_neg (show ¬ (g a).1.2 = 0 from h)]
        show Sum.inl _ = Sum.inl _
        congr 1
        obtain ⟨⟨n, s⟩, hs⟩ := a
        apply Subtype.ext
        fin_cases s
        · exact absurd rfl h
        · exact Prod.ext (show n + 1 - 1 = n - 1 + 1 by ring) rfl
        · rfl
        · rfl
        · rfl
        · rfl
    · rw [stack_glue_inr]
      refine Eq.trans ?_ (stack_glue_inr w w' (i + 1) i' (e a)).symm
      by_cases h : a.1.2 = 2
      · rw [if_pos h, if_pos (show (e a).1.2 = 2 from h)]
        show Sum.inl _ = Sum.inl _
        congr 1
        apply Subtype.ext
        refine Prod.ext ?_ rfl
        show a.1.1 + (i' + 1) - 1 = a.1.1 + i'
        ring
      · rw [if_neg h, if_neg (show ¬ (e a).1.2 = 2 from h)]
        rfl
  · intro j; rfl
  · intro j
    show Sum.inl _ = Sum.inl _
    congr 1
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    show j - i - 1 = j - (i + 1)
    ring

theorem stack_cA' (k : ℕ) [NeZero k] (i : ZMod k) :
    stackL (cA' k i) (bvCycle k) = stackL (cA k (i + 1)) (bvCycle k) := by
  rw [cA', cA, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : bvCycle k = ∑ i' : ZMod k, cA k (i' + 1) := by
    have h := Equiv.sum_comp (Equiv.addRight (1 : ZMod k)) (fun i => cA k i)
    simp only [Equiv.coe_addRight] at h
    rw [h, bvCycle_eq]
  conv_lhs => rw [h1]
  rw [bvCycle_eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [cA, cA, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j' _ => stack_rot _ _ _ _

theorem sum_zmod {k : ℕ} [NeZero k] (f : ZMod k → Chain k) :
    ∑ m ∈ Finset.range k, f (m : ZMod k) = ∑ i : ZMod k, f i := by
  refine Finset.sum_bij' (fun m _ => (m : ZMod k)) (fun i _ => i.val) ?_ ?_ ?_ ?_ ?_
  · intro m _; exact Finset.mem_univ _
  · intro i _; exact Finset.mem_range.2 (ZMod.val_lt i)
  · intro m hm; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hm)
  · intro i _; exact ZMod.natCast_zmod_val i
  · intro m _; rfl

theorem sum_even {k : ℕ} (f : ℕ → Chain k) (p : ℕ) :
    ∑ l ∈ Finset.range p, (f (2 * l) + f (2 * l + 1)) = ∑ m ∈ Finset.range (p + p), f m := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih, show p + 1 + (p + 1) = (p + p) + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, show p + p = 2 * p by ring, add_assoc]

/-- the cobounding 3-chain -/
noncomputable def cB (k p : ℕ) [NeZero k] : Chain k :=
  ∑ l ∈ Finset.range p, stackL (cD k ((2 * l : ℕ) : ZMod k)) (bvCycle k)

theorem bd_cB (k p : ℕ) [NeZero k] (hk : k = p + p) :
    boundary k (cB k p) = stack (bvCycle k) (bvCycle k) := by
  rw [cB, map_sum, ← stackL_apply]
  have h1 : ∀ l : ℕ, boundary k (stackL (cD k ((2 * l : ℕ) : ZMod k)) (bvCycle k)) =
      stackL (cA k ((2 * l : ℕ) : ZMod k)) (bvCycle k) +
        stackL (cA k ((2 * l + 1 : ℕ) : ZMod k)) (bvCycle k) := by
    intro l
    rw [bd_stack, bd_cycle, map_zero, add_zero, bd_cD, map_add, LinearMap.add_apply, stack_cA']
    congr 3; push_cast; rfl
  rw [Finset.sum_congr rfl fun l _ => h1 l,
    sum_even (fun m => stackL (cA k ((m : ℕ) : ZMod k)) (bvCycle k)) p, ← hk,
    sum_zmod (fun i => stackL (cA k i) (bvCycle k))]
  have h2 : stackL (bvCycle k) = ∑ i, stackL (cA k i) := by rw [bvCycle_eq, map_sum]
  rw [h2, LinearMap.sum_apply]

/-- chains all of whose cells are polygonal decompositions -/
def good (k : ℕ) : Submodule (ZMod 2) (Chain k) :=
  Finsupp.supported (ZMod 2) (ZMod 2) {q | ∃ α : Gluing k, α.IsPolygonal ∧ ⟦α⟧ = q}

theorem good_iff {k : ℕ} (c : Chain k) :
    c ∈ good k ↔ ∀ q ∈ c.support, ∃ α : Gluing k, α.IsPolygonal ∧ ⟦α⟧ = q := by
  rw [good, Finsupp.mem_supported]; rfl

theorem good_single {k : ℕ} {α : Gluing k} (h : α.IsPolygonal) : Finsupp.single (⟦α⟧ : Cell k) 1 ∈ good k :=
  Finsupp.single_mem_supported _ _ ⟨α, h, rfl⟩

theorem strip_poly {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) : (strip w i).IsPolygonal := by
  have hinj : Function.Injective (strip w i).next := by
    rintro ⟨⟨n, s⟩, h⟩ ⟨⟨n', s'⟩, h'⟩ hh
    have h1 : n = n' := congrArg (fun z => z.1.1) hh
    subst h1
    have h2 : (w n).next s = (w n).next s' := congrArg (fun z => z.1.2) hh
    have key : ∀ t : Filling, Function.Injective t.next := by
      intro t; cases t <;> (unfold Function.Injective; decide)
    exact Subtype.ext (Prod.ext rfl (key _ h2))
  haveI := (strip w i).fin
  refine ⟨Finite.injective_iff_bijective.1 hinj, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨n, s⟩, h⟩
    have key : ∀ t : Filling, ∀ s : Fin 6, (s.val < 4 ∨ t ≠ .S) → t.next s ≠ s ∧ t.next (t.next s) ≠ s := by
      intro t
      cases t
      · have : ∀ s : Fin 6, Filling.next .R s ≠ s ∧ Filling.next .R (Filling.next .R s) ≠ s := by decide
        exact fun s _ => this s
      · have : ∀ s : Fin 6, Filling.next .L s ≠ s ∧ Filling.next .L (Filling.next .L s) ≠ s := by decide
        exact fun s _ => this s
      · have : ∀ s : Fin 6, s.val < 4 → Filling.next .S s ≠ s ∧ Filling.next .S (Filling.next .S s) ≠ s := by
          decide
        exact fun s hs => this s (hs.resolve_right (by simp))
    have := key (w n) s h
    exact ⟨fun h' => this.1 (congrArg (fun z => z.1.2) h'), fun h' => this.2 (congrArg (fun z => z.1.2) h')⟩
  · rintro ⟨⟨n, s⟩, h⟩; apply Subtype.ext; fin_cases s <;> simp [strip]
  · rintro (a | a) (b | b) h
    · have : a = b := congrArg (fun z => z.1.1) h
      rw [this]
    · have : (0 : Fin 6) = 2 := congrArg (fun z => z.1.2) h
      exact absurd this (by decide)
    · have : (2 : Fin 6) = 0 := congrArg (fun z => z.1.2) h
      exact absurd this (by decide)
    · have : a - i = b - i := congrArg (fun z => z.1.1) h
      rw [sub_left_inj.1 this]
  · rintro a
    have h1 : a ∈ Set.range (Sum.elim (strip w i).inn (strip w i).out) ↔ a.1.2 = 0 ∨ a.1.2 = 2 := by
      rw [← strip_inn_iff w i, ← strip_out_iff w i]
      constructor
      · rintro ⟨j | j, hj⟩
        · exact Or.inl ⟨j, hj⟩
        · exact Or.inr ⟨j, hj⟩
      · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
        · exact ⟨Sum.inl j, hj⟩
        · exact ⟨Sum.inr j, hj⟩
    rw [h1]
    obtain ⟨⟨n, s⟩, h⟩ := a
    have h2 : (strip w i).glue ⟨(n, s), h⟩ = ⟨(n, s), h⟩ ↔
      ((strip w i).glue ⟨(n, s), h⟩).1 = (n, s) := Subtype.ext_iff
    refine h2.trans ?_
    clear h2 h1
    fin_cases s <;> simp [strip]

theorem stack_poly {k : ℕ} {α β : Gluing k} (ha : α.IsPolygonal) (hb : β.IsPolygonal) :
    (α.stack β).IsPolygonal := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := ha
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  have ai : Function.Injective α.inn := fun x y h => Sum.inl_injective (a4 (show Sum.elim α.inn α.out (Sum.inl x) = Sum.elim α.inn α.out (Sum.inl y) from h))
  have bo : Function.Injective β.out := fun x y h => Sum.inr_injective (b4 (show Sum.elim β.inn β.out (Sum.inr x) = Sum.elim β.inn β.out (Sum.inr y) from h))
  have aio : ∀ x y, α.inn x ≠ α.out y := fun x y h => by
    have := a4 (show Sum.elim α.inn α.out (Sum.inl x) = Sum.elim α.inn α.out (Sum.inr y) from h)
    simp at this
  have bio : ∀ x y, β.inn x ≠ β.out y := fun x y h => by
    have := b4 (show Sum.elim β.inn β.out (Sum.inl x) = Sum.elim β.inn β.out (Sum.inr y) from h)
    simp at this
  have g1 : ∀ j, (α.stack β).glue (Sum.inl (α.inn j)) = Sum.inr (β.out j) := by
    intro j
    have h : ∃ j', α.inn j' = α.inn j := ⟨j, rfl⟩
    refine (dif_pos h).trans ?_
    rw [ai h.choose_spec]
  have g2 : ∀ a, (¬ ∃ j, α.inn j = a) → (α.stack β).glue (Sum.inl a) = Sum.inl (α.glue a) := fun a h => dif_neg h
  have g3 : ∀ j, (α.stack β).glue (Sum.inr (β.out j)) = Sum.inl (α.inn j) := by
    intro j
    have h : ∃ j', β.out j' = β.out j := ⟨j, rfl⟩
    refine (dif_pos h).trans ?_
    rw [bo h.choose_spec]
  have g4 : ∀ a, (¬ ∃ j, β.out j = a) → (α.stack β).glue (Sum.inr a) = Sum.inr (β.glue a) := fun a h => dif_neg h
  have a6 : ∀ a, (¬ ∃ j, α.inn j = a) → ¬ ∃ j, α.inn j = α.glue a := by
    rintro a h ⟨j, hj⟩
    have h1 : α.glue (α.inn j) = α.inn j := (a5 _).2 ⟨Sum.inl j, rfl⟩
    rw [hj, a3] at h1
    exact h ⟨j, hj.trans h1.symm⟩
  have b6 : ∀ a, (¬ ∃ j, β.out j = a) → ¬ ∃ j, β.out j = β.glue a := by
    rintro a h ⟨j, hj⟩
    have h1 : β.glue (β.out j) = β.out j := (b5 _).2 ⟨Sum.inr j, rfl⟩
    rw [hj, b3] at h1
    exact h ⟨j, hj.trans h1.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨a1.1.sumMap b1.1, a1.2.sumMap b1.2⟩
  · rintro (a | a)
    · exact ⟨fun h => (a2 a).1 (Sum.inl_injective h), fun h => (a2 a).2 (Sum.inl_injective h)⟩
    · exact ⟨fun h => (b2 a).1 (Sum.inr_injective h), fun h => (b2 a).2 (Sum.inr_injective h)⟩
  · rintro (a | a)
    · by_cases h : ∃ j, α.inn j = a
      · obtain ⟨j, rfl⟩ := h
        exact (congrArg _ (g1 j)).trans (g3 j)
      · refine (congrArg _ (g2 a h)).trans ((g2 _ (a6 a h)).trans ?_)
        rw [a3]
    · by_cases h : ∃ j, β.out j = a
      · obtain ⟨j, rfl⟩ := h
        exact (congrArg _ (g3 j)).trans (g1 j)
      · refine (congrArg _ (g4 a h)).trans ((g4 _ (b6 a h)).trans ?_)
        rw [b3]
  · rintro (x | x) (y | y) h
    · have := b4 (show Sum.elim β.inn β.out (Sum.inl x) = Sum.elim β.inn β.out (Sum.inl y) from Sum.inr_injective h)
      exact this
    · exact absurd h Sum.inr_ne_inl
    · exact absurd h Sum.inl_ne_inr
    · have := a4 (show Sum.elim α.inn α.out (Sum.inr x) = Sum.elim α.inn α.out (Sum.inr y) from Sum.inl_injective h)
      exact this
  · rintro (a | a)
    · by_cases h : ∃ j, α.inn j = a
      · obtain ⟨j, rfl⟩ := h
        constructor
        · intro h; exact absurd ((g1 j).symm.trans h) Sum.inr_ne_inl
        · rintro ⟨x | x, hx⟩
          · exact absurd hx Sum.inr_ne_inl
          · exact absurd (Sum.inl_injective hx).symm (aio _ _)
      · constructor
        · intro h'
          obtain ⟨x | x, hx⟩ := (a5 a).1 (Sum.inl_injective ((g2 a h).symm.trans h'))
          · exact absurd ⟨x, hx⟩ h
          · exact ⟨Sum.inr x, congrArg Sum.inl hx⟩
        · rintro ⟨x | x, hx⟩
          · exact absurd hx Sum.inr_ne_inl
          · exact (g2 a h).trans (congrArg Sum.inl ((a5 a).2 ⟨Sum.inr x, Sum.inl_injective hx⟩))
    · by_cases h : ∃ j, β.out j = a
      · obtain ⟨j, rfl⟩ := h
        constructor
        · intro h; exact absurd ((g3 j).symm.trans h) Sum.inl_ne_inr
        · rintro ⟨x | x, hx⟩
          · exact absurd (Sum.inr_injective hx) (bio _ _)
          · exact absurd hx Sum.inl_ne_inr
      · constructor
        · intro h'
          obtain ⟨x | x, hx⟩ := (b5 a).1 (Sum.inr_injective ((g4 a h).symm.trans h'))
          · exact ⟨Sum.inl x, congrArg Sum.inr hx⟩
          · exact absurd ⟨x, hx⟩ h
        · rintro ⟨x | x, hx⟩
          · exact (g4 a h).trans (congrArg Sum.inr ((b5 a).2 ⟨Sum.inl x, Sum.inr_injective hx⟩))
          · exact absurd hx Sum.inl_ne_inr

theorem good_st {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) : st w i ∈ good k :=
  good_single (strip_poly w i)

theorem good_bv (k : ℕ) [NeZero k] : bvCycle k ∈ good k :=
  Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => good_st _ _


/-- the polygon of `d` is a triangle -/
def Tri {k : ℕ} (α : Gluing k) (d : α.D) : Prop := α.next (α.next (α.next d)) = d

/-- exactly one polygon is not a triangle, and it is a square -/
def Str {k : ℕ} (α : Gluing k) : Prop :=
  (∀ d, ¬ Tri α d → α.next (α.next (α.next (α.next d))) = d) ∧
    ∃ q, ¬ Tri α q ∧ ∀ d, ¬ Tri α d → ∃ i : ℕ, α.next^[i] q = d

/-- the states of the state sum -/
def Lab {k : ℕ} (α : Gluing k) (l : α.D → ZMod 2) : Prop :=
  ((∀ d, l (α.glue d) = l d) ∧ (∀ j, l (α.inn j) = if j = 0 then 1 else 0) ∧
    (∀ j, l (α.out j) = if j = 0 then 1 else 0)) ∧
  (∀ d, Tri α d → l d + l (α.next d) + l (α.next (α.next d)) = 0) ∧ (∀ d, ¬ Tri α d → l d = 1)

open Classical in
/-- the state sum -/
noncomputable def sts {k : ℕ} (α : Gluing k) : ZMod 2 :=
  if Str α then (Nat.card {l // Lab α l} : ZMod 2) else 0

theorem sts_congr {k : ℕ} {α β : Gluing k} (h : α ≈ β) : sts α = sts β := by
  obtain ⟨e, h1, h2, h3, h4⟩ := h
  have ht : ∀ d, Tri β (e d) ↔ Tri α d := by
    intro d; unfold Tri; rw [← h1, ← h1, ← h1]; exact e.apply_eq_iff_eq
  have hs : Str α ↔ Str β := by
    unfold Str
    refine and_congr ?_ ?_
    · rw [← e.forall_congr_right]
      refine forall_congr' fun d => ?_
      rw [ht, ← h1, ← h1, ← h1, ← h1, e.apply_eq_iff_eq]
    · rw [← e.exists_congr_right]
      refine exists_congr fun q => ?_
      rw [ht, ← e.forall_congr_right]
      refine and_congr Iff.rfl (forall_congr' fun d => ?_)
      rw [ht]
      refine imp_congr Iff.rfl (exists_congr fun i => ?_)
      rw [← iter_map e h1, e.apply_eq_iff_eq]
  have hl : ∀ l : β.D → ZMod 2, Lab α (l ∘ e) ↔ Lab β l := by
    intro l
    unfold Lab
    refine and_congr (and_congr ?_ (and_congr ?_ ?_)) (and_congr ?_ ?_)
    · rw [← e.forall_congr_right]
      refine forall_congr' fun d => ?_
      rw [← h2]; rfl
    · refine forall_congr' fun d => ?_
      rw [← h3]; rfl
    · refine forall_congr' fun d => ?_
      rw [← h4]; rfl
    · rw [← e.forall_congr_right]
      refine forall_congr' fun d => ?_
      rw [ht, ← h1, ← h1]; rfl
    · rw [← e.forall_congr_right]
      refine forall_congr' fun d => ?_
      rw [ht]; rfl
  have hc : Nat.card {l // Lab α l} = Nat.card {l // Lab β l} := by
    refine (Nat.card_congr ((Equiv.arrowCongr e (Equiv.refl _)).symm.subtypeEquiv ?_)).symm
    intro l
    exact (hl l).symm
  unfold sts
  rw [hc]
  by_cases h : Str α
  · rw [if_pos h, if_pos (hs.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (hs.2 h'))]

/-- the state sum as a functional on chains -/
noncomputable def stsL (k : ℕ) : Chain k →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun q => sts q.out

theorem stsL_mk {k : ℕ} (α : Gluing k) : stsL k (Finsupp.single ⟦α⟧ 1) = sts α := by
  rw [stsL, Finsupp.linearCombination_single, one_smul]
  exact sts_congr (Quotient.mk_out α)

section cutfacts
variable {k : ℕ} {α : Gluing k} {d e : α.D}

theorem c1 {x : α.D} (h : α.next x = d) : (α.cut d e).next (Sum.inl x) = Sum.inr true := if_pos h

theorem c2 (hde : d ≠ e) {x : α.D} (h : α.next x = e) : (α.cut d e).next (Sum.inl x) = Sum.inr false :=
  (if_neg (fun h' => hde (h'.symm.trans h))).trans (if_pos h)

theorem c3 {x : α.D} (h : α.next x ≠ d) (h' : α.next x ≠ e) :
    (α.cut d e).next (Sum.inl x) = Sum.inl (α.next x) :=
  (if_neg h).trans (if_neg h')

theorem c4 : (α.cut d e).next (Sum.inr true) = Sum.inl e := rfl

theorem c5 : (α.cut d e).next (Sum.inr false) = Sum.inl d := rfl

end cutfacts

/-- gluing and boundary conditions -/
def Gl {k : ℕ} (α : Gluing k) (l : α.D → ZMod 2) : Prop :=
  (∀ d, l (α.glue d) = l d) ∧ (∀ j, l (α.inn j) = if j = 0 then 1 else 0) ∧
    (∀ j, l (α.out j) = if j = 0 then 1 else 0)

/-- local conditions away from the set `O` -/
def Base {k : ℕ} (α : Gluing k) (O : Set α.D) (l : α.D → ZMod 2) : Prop :=
  Gl α l ∧ ∀ x, x ∉ O → (Tri α x → l x + l (α.next x) + l (α.next (α.next x)) = 0) ∧ (¬ Tri α x → l x = 1)

theorem gl_cut {k : ℕ} (α : Gluing k) (d e : α.D) (l : α.D ⊕ Bool → ZMod 2) :
    Gl (α.cut d e) l ↔ Gl α (l ∘ Sum.inl) ∧ l (Sum.inr true) = l (Sum.inr false) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun d => h1 (Sum.inl d), h2, h3⟩, (h1 (Sum.inr true)).symm⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    refine ⟨?_, h2, h3⟩
    rintro (x | b)
    · exact h1 x
    · cases b
      · exact h4
      · exact h4.symm

theorem sts_cut_A {k : ℕ} (α : Gluing k) (hN : Function.Injective α.next) (u : Fin 4 → α.D)
    (hu : Function.Injective u) (hu1 : ∀ i, α.next (u i) = u (i + 1))
    (h4 : ∀ x, x ∉ Set.range u → ¬ Tri α x → α.next (α.next (α.next (α.next x))) = x)
    (hq : ∃ q, q ∉ Set.range u ∧ ¬ Tri α q ∧ ∀ x, x ∉ Set.range u → ¬ Tri α x → ∃ i : ℕ, α.next^[i] q = x) :
    sts (α.cut (u 0) (u 2)) =
      (Nat.card {l : α.D → ZMod 2 // Base α (Set.range u) l ∧ l (u 0) + l (u 1) + l (u 2) + l (u 3) = 0} : ZMod 2) := by
  have n0 : α.next (u 0) = u 1 := hu1 0
  have n1 : α.next (u 1) = u 2 := hu1 1
  have n2 : α.next (u 2) = u 3 := hu1 2
  have n3 : α.next (u 3) = u 0 := hu1 3
  have ne : ∀ i j : Fin 4, i ≠ j → u i ≠ u j := fun i j h h' => h (hu h')
  have hde : u 0 ≠ u 2 := ne 0 2 (by decide)
  have C0 : (α.cut (u 0) (u 2)).next (Sum.inl (u 0)) = Sum.inl (u 1) := by
    rw [c3 (by rw [n0]; exact ne 1 0 (by decide)) (by rw [n0]; exact ne 1 2 (by decide)), n0]
  have C1 : (α.cut (u 0) (u 2)).next (Sum.inl (u 1)) = Sum.inr false := c2 hde n1
  have C2 : (α.cut (u 0) (u 2)).next (Sum.inl (u 2)) = Sum.inl (u 3) := by
    rw [c3 (by rw [n2]; exact ne 3 0 (by decide)) (by rw [n2]; exact ne 3 2 (by decide)), n2]
  have C3 : (α.cut (u 0) (u 2)).next (Sum.inl (u 3)) = Sum.inr true := c1 n3
  have out : ∀ x, x ∉ Set.range u → α.next x ∉ Set.range u := by
    rintro x hx ⟨i, hi⟩
    apply hx
    refine ⟨i - 1, hN ?_⟩
    rw [hu1, sub_add_cancel, hi]
  have Cx : ∀ x, x ∉ Set.range u → (α.cut (u 0) (u 2)).next (Sum.inl x) = Sum.inl (α.next x) := by
    intro x hx
    have := out x hx
    exact c3 (fun h => this ⟨0, h.symm⟩) (fun h => this ⟨2, h.symm⟩)
  have Ci : ∀ i : ℕ, ∀ x, x ∉ Set.range u → (α.cut (u 0) (u 2)).next^[i] (Sum.inl x) = Sum.inl (α.next^[i] x) := by
    intro i
    induction i with
    | zero => intro x _; rfl
    | succ i ih =>
      intro x hx
      refine (congrArg _ (Cx x hx)).trans (ih _ (out x hx))
  have Tu : ∀ i, Tri (α.cut (u 0) (u 2)) (Sum.inl (u i)) := by
    intro i
    unfold Tri
    fin_cases i
    · show (α.cut (u 0) (u 2)).next ((α.cut (u 0) (u 2)).next ((α.cut (u 0) (u 2)).next (Sum.inl (u 0)))) = _
      rw [C0, C1, c5]; rfl
    · show (α.cut (u 0) (u 2)).next ((α.cut (u 0) (u 2)).next ((α.cut (u 0) (u 2)).next (Sum.inl (u 1)))) = _
      rw [C1, c5, C0]; rfl
    · show (α.cut (u 0) (u 2)).next ((α.cut (u 0) (u 2)).next ((α.cut (u 0) (u 2)).next (Sum.inl (u 2)))) = _
      rw [C2, C3, c4]; rfl
    · show (α.cut (u 0) (u 2)).next ((α.cut (u 0) (u 2)).next ((α.cut (u 0) (u 2)).next (Sum.inl (u 3)))) = _
      rw [C3, c4, C2]; rfl
  have Tb : ∀ b, Tri (α.cut (u 0) (u 2)) (Sum.inr b) := by
    intro b
    unfold Tri
    cases b
    · rw [c5, C0, C1]
    · rw [c4, C2, C3]
  have Tx : ∀ x, x ∉ Set.range u → (Tri (α.cut (u 0) (u 2)) (Sum.inl x) ↔ Tri α x) := by
    intro x hx
    unfold Tri
    rw [Cx x hx, Cx _ (out x hx), Cx _ (out _ (out x hx))]
    exact Sum.inl_injective.eq_iff
  have hS : Str (α.cut (u 0) (u 2)) := by
    constructor
    · rintro (x | b) hx
      · by_cases hxu : x ∈ Set.range u
        · obtain ⟨i, rfl⟩ := hxu; exact absurd (Tu i) hx
        · rw [Cx x hxu, Cx _ (out x hxu), Cx _ (out _ (out x hxu)), Cx _ (out _ (out _ (out x hxu))),
            h4 x hxu (fun h => hx ((Tx x hxu).2 h))]
      · exact absurd (Tb b) hx
    · obtain ⟨q, hq1, hq2, hq3⟩ := hq
      refine ⟨Sum.inl q, fun h => hq2 ((Tx q hq1).1 h), ?_⟩
      rintro (x | b) hx
      · by_cases hxu : x ∈ Set.range u
        · obtain ⟨i, rfl⟩ := hxu; exact absurd (Tu i) hx
        · obtain ⟨i, hi⟩ := hq3 x hxu (fun h => hx ((Tx x hxu).2 h))
          exact ⟨i, by rw [Ci i q hq1, hi]⟩
      · exact absurd (Tb b) hx
  rw [sts, if_pos hS]
  congr 1
  have key : ∀ l : α.D ⊕ Bool → ZMod 2, Lab (α.cut (u 0) (u 2)) l ↔
      (Base α (Set.range u) (l ∘ Sum.inl) ∧ l (Sum.inl (u 0)) + l (Sum.inl (u 1)) + l (Sum.inl (u 2)) + l (Sum.inl (u 3)) = 0) ∧
        l (Sum.inr true) = l (Sum.inl (u 0)) + l (Sum.inl (u 1)) ∧
        l (Sum.inr false) = l (Sum.inl (u 0)) + l (Sum.inl (u 1)) := by
    intro l
    have ar : ∀ a b c d v w : ZMod 2, a + b + v = 0 → c + d + w = 0 → w = v →
        a + b + c + d = 0 ∧ w = a + b ∧ v = a + b := by decide
    have ar2 : ∀ a b c d v w : ZMod 2, a + b + c + d = 0 → w = a + b → v = a + b →
        (a + b + v = 0 ∧ b + v + a = 0 ∧ v + a + b = 0) ∧ (c + d + w = 0 ∧ d + w + c = 0 ∧ w + c + d = 0) := by decide
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1 := (gl_cut α (u 0) (u 2) l).1 h1
      have e0 := h2 _ (Tu 0)
      have e2 := h2 _ (Tu 2)
      rw [C0, C1] at e0
      rw [C2, C3] at e2
      have := ar _ _ _ _ _ _ e0 e2 h1.2
      refine ⟨⟨⟨h1.1, ?_⟩, this.1⟩, this.2⟩
      intro x hx
      constructor
      · intro ht
        have := h2 _ ((Tx x hx).2 ht)
        rw [Cx x hx, Cx _ (out x hx)] at this
        exact this
      · intro ht
        exact h3 _ (fun h => ht ((Tx x hx).1 h))
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
      have hh := ar2 _ _ _ _ _ _ h3 h4 h5
      refine ⟨(gl_cut α (u 0) (u 2) l).2 ⟨h1, h4.trans h5.symm⟩, ?_, ?_⟩
      · rintro (x | b) ht
        · by_cases hxu : x ∈ Set.range u
          · obtain ⟨i, rfl⟩ := hxu
            fin_cases i
            · show l (Sum.inl (u 0)) + l ((α.cut (u 0) (u 2)).next (Sum.inl (u 0))) + l ((α.cut (u 0) (u 2)).next ((α.cut (u 0) (u 2)).next (Sum.inl (u 0)))) = 0
              rw [C0, C1]; exact hh.1.1
            · show l (Sum.inl (u 1)) + l ((α.cut (u 0) (u 2)).next (Sum.inl (u 1))) + l ((α.cut (u 0) (u 2)).next ((α.cut (u 0) (u 2)).next (Sum.inl (u 1)))) = 0
              rw [C1, c5]; exact hh.1.2.1
            · show l (Sum.inl (u 2)) + l ((α.cut (u 0) (u 2)).next (Sum.inl (u 2))) + l ((α.cut (u 0) (u 2)).next ((α.cut (u 0) (u 2)).next (Sum.inl (u 2)))) = 0
              rw [C2, C3]; exact hh.2.1
            · show l (Sum.inl (u 3)) + l ((α.cut (u 0) (u 2)).next (Sum.inl (u 3))) + l ((α.cut (u 0) (u 2)).next ((α.cut (u 0) (u 2)).next (Sum.inl (u 3)))) = 0
              rw [C3, c4]; exact hh.2.2.1
          · rw [Cx x hxu, Cx _ (out x hxu)]
            exact (h2 x hxu).1 ((Tx x hxu).1 ht)
        · cases b
          · rw [c5, C0]; exact hh.1.2.2
          · rw [c4, C2]; exact hh.2.2.2
      · rintro (x | b) ht
        · by_cases hxu : x ∈ Set.range u
          · obtain ⟨i, rfl⟩ := hxu; exact absurd (Tu i) ht
          · exact (h2 x hxu).2 (fun h => ht ((Tx x hxu).2 h))
        · exact absurd (Tb b) ht
  refine Nat.card_congr ⟨fun l => ⟨l.1 ∘ Sum.inl, ((key l.1).1 l.2).1⟩,
    fun l => ⟨Sum.elim l.1 (fun _ => l.1 (u 0) + l.1 (u 1)), (key _).2 ⟨l.2, rfl, rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨l, hl⟩
    have := ((key l).1 hl).2
    apply Subtype.ext
    funext x
    rcases x with x | b
    · rfl
    · cases b
      · exact this.2.symm
      · exact this.1.symm
  · rintro ⟨l, hl⟩; rfl

theorem sts_cut_B {k : ℕ} (α : Gluing k) (hN : Function.Injective α.next) (u : Fin 5 → α.D)
    (hu : Function.Injective u) (hu1 : ∀ i, α.next (u i) = u (i + 1))
    (h4 : ∀ x, x ∉ Set.range u → Tri α x) :
    sts (α.cut (u 0) (u 2)) =
      (Nat.card {l : α.D → ZMod 2 // Base α (Set.range u) l ∧
        (l (u 0) + l (u 1) = 1 ∧ l (u 2) = 1 ∧ l (u 3) = 1 ∧ l (u 4) = 1)} : ZMod 2) := by
  have n0 : α.next (u 0) = u 1 := hu1 0
  have n1 : α.next (u 1) = u 2 := hu1 1
  have n2 : α.next (u 2) = u 3 := hu1 2
  have n3 : α.next (u 3) = u 4 := hu1 3
  have n4 : α.next (u 4) = u 0 := hu1 4
  have ne : ∀ i j : Fin 5, i ≠ j → u i ≠ u j := fun i j h h' => h (hu h')
  have hde : u 0 ≠ u 2 := ne 0 2 (by decide)
  have C0 : (α.cut (u 0) (u 2)).next (Sum.inl (u 0)) = Sum.inl (u 1) := by
    rw [c3 (by rw [n0]; exact ne 1 0 (by decide)) (by rw [n0]; exact ne 1 2 (by decide)), n0]
  have C1 : (α.cut (u 0) (u 2)).next (Sum.inl (u 1)) = Sum.inr false := c2 hde n1
  have C2 : (α.cut (u 0) (u 2)).next (Sum.inl (u 2)) = Sum.inl (u 3) := by
    rw [c3 (by rw [n2]; exact ne 3 0 (by decide)) (by rw [n2]; exact ne 3 2 (by decide)), n2]
  have C3 : (α.cut (u 0) (u 2)).next (Sum.inl (u 3)) = Sum.inl (u 4) := by
    rw [c3 (by rw [n3]; exact ne 4 0 (by decide)) (by rw [n3]; exact ne 4 2 (by decide)), n3]
  have C4 : (α.cut (u 0) (u 2)).next (Sum.inl (u 4)) = Sum.inr true := c1 n4
  have out : ∀ x, x ∉ Set.range u → α.next x ∉ Set.range u := by
    rintro x hx ⟨i, hi⟩
    apply hx
    refine ⟨i - 1, hN ?_⟩
    rw [hu1, sub_add_cancel, hi]
  have Cx : ∀ x, x ∉ Set.range u → (α.cut (u 0) (u 2)).next (Sum.inl x) = Sum.inl (α.next x) := by
    intro x hx
    have := out x hx
    exact c3 (fun h => this ⟨0, h.symm⟩) (fun h => this ⟨2, h.symm⟩)
  have T0 : Tri (α.cut (u 0) (u 2)) (Sum.inl (u 0)) := by unfold Tri; rw [C0, C1, c5]
  have T1 : Tri (α.cut (u 0) (u 2)) (Sum.inl (u 1)) := by unfold Tri; rw [C1, c5, C0]
  have Tf : Tri (α.cut (u 0) (u 2)) (Sum.inr false) := by unfold Tri; rw [c5, C0, C1]
  have T2 : ¬ Tri (α.cut (u 0) (u 2)) (Sum.inl (u 2)) := by unfold Tri; rw [C2, C3, C4]; exact Sum.inr_ne_inl
  have T3 : ¬ Tri (α.cut (u 0) (u 2)) (Sum.inl (u 3)) := by
    unfold Tri; rw [C3, C4, c4]; exact fun h => ne 2 3 (by decide) (Sum.inl_injective h)
  have T4 : ¬ Tri (α.cut (u 0) (u 2)) (Sum.inl (u 4)) := by
    unfold Tri; rw [C4, c4, C2]; exact fun h => ne 3 4 (by decide) (Sum.inl_injective h)
  have Tt : ¬ Tri (α.cut (u 0) (u 2)) (Sum.inr true) := by
    unfold Tri; rw [c4, C2, C3]; exact Sum.inl_ne_inr
  have Tx : ∀ x, x ∉ Set.range u → Tri (α.cut (u 0) (u 2)) (Sum.inl x) := by
    intro x hx
    unfold Tri
    rw [Cx x hx, Cx _ (out x hx), Cx _ (out _ (out x hx)), h4 x hx]
  have cases : ∀ x : α.D, x = u 0 ∨ x = u 1 ∨ x = u 2 ∨ x = u 3 ∨ x = u 4 ∨ x ∉ Set.range u := by
    intro x
    by_cases hxu : x ∈ Set.range u
    · obtain ⟨i, rfl⟩ := hxu
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hxu))))
  have hS : Str (α.cut (u 0) (u 2)) := by
    constructor
    · rintro (x | b) hx
      · rcases cases x with rfl | rfl | rfl | rfl | rfl | h
        · exact absurd T0 hx
        · exact absurd T1 hx
        · rw [C2, C3, C4, c4]
        · rw [C3, C4, c4, C2]
        · rw [C4, c4, C2, C3]
        · exact absurd (Tx x h) hx
      · cases b
        · exact absurd Tf hx
        · rw [c4, C2, C3, C4]
    · refine ⟨Sum.inl (u 2), T2, ?_⟩
      rintro (x | b) hx
      · rcases cases x with rfl | rfl | rfl | rfl | rfl | h
        · exact absurd T0 hx
        · exact absurd T1 hx
        · exact ⟨0, rfl⟩
        · exact ⟨1, C2⟩
        · exact ⟨2, (congrArg _ C2).trans C3⟩
        · exact absurd (Tx x h) hx
      · cases b
        · exact absurd Tf hx
        · exact ⟨3, (congrArg _ ((congrArg _ C2).trans C3)).trans C4⟩
  rw [sts, if_pos hS]
  congr 1
  have key : ∀ l : α.D ⊕ Bool → ZMod 2, Lab (α.cut (u 0) (u 2)) l ↔
      (Base α (Set.range u) (l ∘ Sum.inl) ∧ (l (Sum.inl (u 0)) + l (Sum.inl (u 1)) = 1 ∧ l (Sum.inl (u 2)) = 1 ∧
        l (Sum.inl (u 3)) = 1 ∧ l (Sum.inl (u 4)) = 1)) ∧ l (Sum.inr true) = 1 ∧ l (Sum.inr false) = 1 := by
    intro l
    have ar : ∀ a b v : ZMod 2, a + b + v = 0 → v = 1 → a + b = 1 := by decide
    have ar2 : ∀ a b v : ZMod 2, a + b = 1 → v = 1 → (a + b + v = 0 ∧ b + v + a = 0 ∧ v + a + b = 0) := by decide
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h1 := (gl_cut α (u 0) (u 2) l).1 h1
      have e0 := h2 _ T0
      rw [C0, C1] at e0
      have ht := h3 _ Tt
      have hf := h1.2.symm.trans ht
      refine ⟨⟨⟨h1.1, ?_⟩, ar _ _ _ e0 hf, h3 _ T2, h3 _ T3, h3 _ T4⟩, ht, hf⟩
      intro x hx
      refine ⟨fun _ => ?_, fun h => absurd (h4 x hx) h⟩
      have := h2 _ (Tx x hx)
      rw [Cx x hx, Cx _ (out x hx)] at this
      exact this
    · rintro ⟨⟨⟨h1, h2⟩, h3, e2, e3, e4⟩, ht, hf⟩
      have hh := ar2 _ _ _ h3 hf
      refine ⟨(gl_cut α (u 0) (u 2) l).2 ⟨h1, ht.trans hf.symm⟩, ?_, ?_⟩
      · rintro (x | b) hx
        · rcases cases x with rfl | rfl | rfl | rfl | rfl | h
          · rw [C0, C1]; exact hh.1
          · rw [C1, c5]; exact hh.2.1
          · exact absurd hx T2
          · exact absurd hx T3
          · exact absurd hx T4
          · rw [Cx x h, Cx _ (out x h)]
            exact (h2 x h).1 (h4 x h)
        · cases b
          · rw [c5, C0]; exact hh.2.2
          · exact absurd hx Tt
      · rintro (x | b) hx
        · rcases cases x with rfl | rfl | rfl | rfl | rfl | h
          · exact absurd T0 hx
          · exact absurd T1 hx
          · exact e2
          · exact e3
          · exact e4
          · exact absurd (Tx x h) hx
        · cases b
          · exact hf
          · exact ht
  refine Nat.card_congr ⟨fun l => ⟨l.1 ∘ Sum.inl, ((key l.1).1 l.2).1⟩,
    fun l => ⟨Sum.elim l.1 (fun _ => 1), (key _).2 ⟨l.2, rfl, rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨l, hl⟩
    have := ((key l).1 hl).2
    apply Subtype.ext
    funext x
    rcases x with x | b
    · rfl
    · cases b
      · exact this.2.symm
      · exact this.1.symm
  · rintro ⟨l, hl⟩; rfl

/-- an orbit of length `m` as a function on `Fin m` -/
theorem orb4 {D : Type} (N : D → D) (hN : Function.Injective N) (h1 : ∀ d, N d ≠ d) (h2 : ∀ d, N (N d) ≠ d)
    (a : D) (ha : N (N (N (N a))) = a) :
    ∃ u : Fin 4 → D, Function.Injective u ∧ (∀ i, N (u i) = u (i + 1)) ∧ u 0 = a ∧ u 2 = N (N a) := by
  refine ⟨![a, N a, N (N a), N (N (N a))], ?_, ?_, rfl, rfl⟩
  · have h3 : N (N (N a)) ≠ a := fun h => h1 a (by rw [h] at ha; exact ha)
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | skip
    · exact absurd hij.symm (h1 a)
    · exact absurd hij.symm (h2 a)
    · exact absurd hij.symm h3
    · exact absurd hij (h1 a)
    · exact absurd hij.symm (h1 _)
    · exact absurd hij.symm (h2 _)
    · exact absurd hij (h2 a)
    · exact absurd hij (h1 _)
    · exact absurd hij.symm (h1 _)
    · exact absurd hij h3
    · exact absurd hij (h2 _)
    · exact absurd hij (h1 _)
  · intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact ha

theorem orb5 {D : Type} (N : D → D) (hN : Function.Injective N) (h1 : ∀ d, N d ≠ d) (h2 : ∀ d, N (N d) ≠ d)
    (a : D) (ha : N (N (N (N (N a)))) = a) :
    ∃ u : Fin 5 → D, Function.Injective u ∧ (∀ i, N (u i) = u (i + 1)) ∧ u 0 = a ∧ u 2 = N (N a) := by
  refine ⟨![a, N a, N (N a), N (N (N a)), N (N (N (N a)))], ?_, ?_, rfl, rfl⟩
  · have h3 : N (N (N a)) ≠ a := fun h => h2 a (by rw [h] at ha; exact ha)
    have h4 : N (N (N (N a))) ≠ a := fun h => h1 a (by rw [h] at ha; exact ha)
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | skip
    · exact absurd hij.symm (h1 a)
    · exact absurd hij.symm (h2 a)
    · exact absurd hij.symm h3
    · exact absurd hij.symm h4
    · exact absurd hij (h1 a)
    · exact absurd hij.symm (h1 _)
    · exact absurd hij.symm (h2 _)
    · exact absurd (hN hij).symm h3
    · exact absurd hij (h2 a)
    · exact absurd hij (h1 _)
    · exact absurd hij.symm (h1 _)
    · exact absurd hij.symm (h2 _)
    · exact absurd hij h3
    · exact absurd hij (h2 _)
    · exact absurd hij (h1 _)
    · exact absurd hij.symm (h1 _)
    · exact absurd hij h4
    · exact absurd (hN hij) h3
    · exact absurd hij (h2 _)
    · exact absurd hij (h1 _)
  · intro i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ha

theorem iter_mod {D : Type} (N : D → D) (q : D) (h : N (N (N (N q))) = q) (i : ℕ) :
    N^[i] q = N^[i % 4] q := by
  conv_lhs => rw [← Nat.mod_add_div i 4]
  rw [Function.iterate_add_apply]
  congr 1
  rw [Function.iterate_mul]
  exact Function.iterate_fixed (f := N^[4]) h _

/-- both members of a pair in one orbit of length 4 -/
theorem orbit_back {D : Type} (N : D → D) (q x y : D) (h : N (N (N (N q))) = q)
    (hx : ∃ i : ℕ, N^[i] q = x) (hy : ∃ i : ℕ, N^[i] q = y) :
    y = x ∨ y = N x ∨ y = N (N x) ∨ y = N (N (N x)) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  rw [iter_mod N q h i, iter_mod N q h j]
  have hi := Nat.mod_lt i (show 4 > 0 by norm_num)
  have hj := Nat.mod_lt j (show 4 > 0 by norm_num)
  generalize i % 4 = a at *
  generalize j % 4 = b at *
  interval_cases a <;> interval_cases b <;> simp [Function.iterate_succ_apply', h]

theorem cinv_false {k : ℕ} {α : Gluing k} {d e z : α.D} (h : (α.cut d e).next (Sum.inl z) = Sum.inr false) :
    α.next z = e := by
  by_cases h1 : α.next z = d
  · rw [c1 h1] at h; exact absurd (Sum.inr_injective h) (by decide)
  · by_contra h2
    rw [c3 h1 h2] at h; exact absurd h Sum.inl_ne_inr

theorem cinv_true {k : ℕ} {α : Gluing k} {d e z : α.D} (hde : d ≠ e)
    (h : (α.cut d e).next (Sum.inl z) = Sum.inr true) : α.next z = d := by
  by_contra h1
  by_cases h2 : α.next z = e
  · rw [c2 hde h2] at h; exact absurd (Sum.inr_injective h) (by decide)
  · rw [c3 h1 h2] at h; exact absurd h Sum.inl_ne_inr

theorem struct {k : ℕ} (α : Gluing k) (hP : α.IsPolygonal) (d e : α.D) (hD : α.IsDiagonal d e)
    (hS : Str (α.cut d e)) :
    (α.next (α.next (α.next (α.next d))) = d ∧ e = α.next (α.next d) ∧
      ∃ q, α.next (α.next (α.next (α.next q))) = q ∧
        (q ≠ d ∧ q ≠ α.next d ∧ q ≠ α.next (α.next d) ∧ q ≠ α.next (α.next (α.next d))) ∧
        ∀ x, (x = d ∨ x = α.next d ∨ x = α.next (α.next d) ∨ x = α.next (α.next (α.next d))) ∨
          (x = q ∨ x = α.next q ∨ x = α.next (α.next q) ∨ x = α.next (α.next (α.next q))) ∨ Tri α x) ∨
    (∃ a, α.next (α.next (α.next (α.next (α.next a)))) = a ∧ s(d, e) = s(a, α.next (α.next a)) ∧
      ∀ x, (x = a ∨ x = α.next a ∨ x = α.next (α.next a) ∨ x = α.next (α.next (α.next a)) ∨
        x = α.next (α.next (α.next (α.next a)))) ∨ Tri α x) := by
  obtain ⟨hB, hn, -⟩ := hP
  have hN := hB.1
  obtain ⟨-, -, hde, hd, he⟩ := hD
  have C1 : (α.cut d e).next (Sum.inl d) = Sum.inl (α.next d) := c3 (hn d).1 hd
  have C2 : (α.cut d e).next (Sum.inl e) = Sum.inl (α.next e) := c3 he (hn e).1
  obtain ⟨hS1, q', hq', hS2⟩ := hS
  have hq4 := hS1 q' hq'
  have yt : Tri (α.cut d e) (Sum.inr false) → α.next (α.next d) = e := by
    intro h; unfold Tri at h; rw [c5, C1] at h; exact cinv_false h
  have xt : Tri (α.cut d e) (Sum.inr true) → α.next (α.next e) = d := by
    intro h; unfold Tri at h; rw [c4, C2] at h; exact cinv_true hde h
  have yn : ¬ Tri (α.cut d e) (Sum.inr false) → α.next (α.next (α.next d)) = e ∧
      (α.cut d e).next (Sum.inl (α.next d)) = Sum.inl (α.next (α.next d)) := by
    intro h
    have h1 : α.next (α.next d) ≠ e := by
      intro h'; apply h; unfold Tri; rw [c5, C1, c2 hde h']
    have h2 : (α.cut d e).next (Sum.inl (α.next d)) = Sum.inl (α.next (α.next d)) := c3 (hn d).2 h1
    have h3 := hS1 _ h
    rw [c5, C1, h2] at h3
    exact ⟨cinv_false h3, h2⟩
  have xn : ¬ Tri (α.cut d e) (Sum.inr true) → α.next (α.next (α.next e)) = d ∧
      (α.cut d e).next (Sum.inl (α.next e)) = Sum.inl (α.next (α.next e)) := by
    intro h
    have h1 : α.next (α.next e) ≠ d := by
      intro h'; apply h; unfold Tri; rw [c4, C2, c1 h']
    have h2 : (α.cut d e).next (Sum.inl (α.next e)) = Sum.inl (α.next (α.next e)) := c3 h1 (hn e).2
    have h3 := hS1 _ h
    rw [c4, C2, h2] at h3
    exact ⟨cinv_true hde h3, h2⟩
  by_cases hy : Tri (α.cut d e) (Sum.inr false)
  · have hy1 := yt hy
    by_cases hx : Tri (α.cut d e) (Sum.inr true)
    · have hx1 := xt hx
      left
      have hd4 : α.next (α.next (α.next (α.next d))) = d := by rw [hy1, hx1]
      refine ⟨hd4, hy1.symm, ?_⟩
      have D1 : (α.cut d e).next (Sum.inl (α.next d)) = Sum.inr false := c2 hde hy1
      have D2 : (α.cut d e).next (Sum.inl (α.next e)) = Sum.inr true := c1 hx1
      have t1 : Tri (α.cut d e) (Sum.inl d) := by unfold Tri; rw [C1, D1, c5]
      have t2 : Tri (α.cut d e) (Sum.inl (α.next d)) := by unfold Tri; rw [D1, c5, C1]
      have t3 : Tri (α.cut d e) (Sum.inl e) := by unfold Tri; rw [C2, D2, c4]
      have t4 : Tri (α.cut d e) (Sum.inl (α.next e)) := by unfold Tri; rw [D2, c4, C2]
      let P : α.D → Prop := fun z => z ≠ d ∧ z ≠ α.next d ∧ z ≠ e ∧ z ≠ α.next e
      have Pn : ∀ z, P z → P (α.next z) := by
        rintro z ⟨p1, p2, p3, p4⟩
        exact ⟨fun h => p4 (hN (h.trans hx1.symm)), fun h => p1 (hN h), fun h => p2 (hN (h.trans hy1.symm)),
          fun h => p3 (hN h)⟩
      have Cz : ∀ z, P z → (α.cut d e).next (Sum.inl z) = Sum.inl (α.next z) := fun z hz =>
        c3 (Pn z hz).1 (Pn z hz).2.2.1
      have Ci : ∀ i : ℕ, ∀ z, P z → (α.cut d e).next^[i] (Sum.inl z) = Sum.inl (α.next^[i] z) := by
        intro i
        induction i with
        | zero => intro z _; rfl
        | succ i ih => intro z hz; exact (congrArg _ (Cz z hz)).trans (ih _ (Pn z hz))
      rcases q' with q | b
      · have hPq : P q := ⟨fun h => hq' (by rw [h]; exact t1), fun h => hq' (by rw [h]; exact t2),
          fun h => hq' (by rw [h]; exact t3), fun h => hq' (by rw [h]; exact t4)⟩
        have q4 : α.next (α.next (α.next (α.next q))) = q := by
          rw [Cz _ hPq, Cz _ (Pn _ hPq), Cz _ (Pn _ (Pn _ hPq)), Cz _ (Pn _ (Pn _ (Pn _ hPq)))] at hq4
          exact Sum.inl_injective hq4
        refine ⟨q, q4, ?_, ?_⟩
        · rw [hy1]; exact hPq
        · intro x
          rw [hy1]
          by_cases hPx : P x
          · right
            by_cases ht : Tri α x
            · exact Or.inr ht
            · left
              have : ¬ Tri (α.cut d e) (Sum.inl x) := by
                intro h; apply ht
                unfold Tri at h
                rw [Cz _ hPx, Cz _ (Pn _ hPx), Cz _ (Pn _ (Pn _ hPx))] at h
                exact Sum.inl_injective h
              obtain ⟨i, hi⟩ := hS2 _ this
              rw [Ci i q hPq] at hi
              exact orbit_back α.next q q x q4 ⟨0, rfl⟩ ⟨i, Sum.inl_injective hi⟩
          · left
            by_contra hc
            push Not at hc
            exact hPx hc
      · cases b
        · exact absurd hy hq'
        · exact absurd hx hq'
    · obtain ⟨hx1, D2⟩ := xn hx
      right
      refine ⟨d, by rw [hy1, hx1], by rw [hy1], ?_⟩
      intro z
      rw [hy1]
      by_contra hc
      push Not at hc
      obtain ⟨⟨p1, p2, p3, p4, p5⟩, ht⟩ := hc
      let P : α.D → Prop := fun z => z ≠ d ∧ z ≠ α.next d ∧ z ≠ e ∧ z ≠ α.next e ∧ z ≠ α.next (α.next e)
      have Pn : ∀ z, P z → P (α.next z) := by
        rintro z ⟨p1, p2, p3, p4, p5⟩
        exact ⟨fun h => p5 (hN (h.trans hx1.symm)), fun h => p1 (hN h), fun h => p2 (hN (h.trans hy1.symm)),
          fun h => p3 (hN h), fun h => p4 (hN h)⟩
      have Cz : ∀ z, P z → (α.cut d e).next (Sum.inl z) = Sum.inl (α.next z) := fun z hz =>
        c3 (Pn z hz).1 (Pn z hz).2.2.1
      have hPz : P z := ⟨p1, p2, p3, p4, p5⟩
      have : ¬ Tri (α.cut d e) (Sum.inl z) := by
        intro h; apply ht
        unfold Tri at h
        rw [Cz _ hPz, Cz _ (Pn _ hPz), Cz _ (Pn _ (Pn _ hPz))] at h
        exact Sum.inl_injective h
      have := orbit_back _ q' _ _ hq4 (hS2 _ hx) (hS2 _ this)
      rw [c4, C2, D2] at this
      rcases this with h | h | h | h
      · exact Sum.inl_ne_inr h
      · exact p3 (Sum.inl_injective h)
      · exact p4 (Sum.inl_injective h)
      · exact p5 (Sum.inl_injective h)
  · obtain ⟨hy1, D1⟩ := yn hy
    by_cases hx : Tri (α.cut d e) (Sum.inr true)
    · have hx1 := xt hx
      right
      refine ⟨e, by rw [hx1, hy1], by rw [hx1]; exact Sym2.eq_swap, ?_⟩
      intro z
      rw [hx1]
      by_contra hc
      push Not at hc
      obtain ⟨⟨p1, p2, p3, p4, p5⟩, ht⟩ := hc
      let P : α.D → Prop := fun z => z ≠ e ∧ z ≠ α.next e ∧ z ≠ d ∧ z ≠ α.next d ∧ z ≠ α.next (α.next d)
      have Pn : ∀ z, P z → P (α.next z) := by
        rintro z ⟨p1, p2, p3, p4, p5⟩
        exact ⟨fun h => p5 (hN (h.trans hy1.symm)), fun h => p1 (hN h), fun h => p2 (hN (h.trans hx1.symm)),
          fun h => p3 (hN h), fun h => p4 (hN h)⟩
      have Cz : ∀ z, P z → (α.cut d e).next (Sum.inl z) = Sum.inl (α.next z) := fun z hz =>
        c3 (Pn z hz).2.2.1 (Pn z hz).1
      have hPz : P z := ⟨p1, p2, p3, p4, p5⟩
      have : ¬ Tri (α.cut d e) (Sum.inl z) := by
        intro h; apply ht
        unfold Tri at h
        rw [Cz _ hPz, Cz _ (Pn _ hPz), Cz _ (Pn _ (Pn _ hPz))] at h
        exact Sum.inl_injective h
      have := orbit_back _ q' _ _ hq4 (hS2 _ hy) (hS2 _ this)
      rw [c5, C1, D1] at this
      rcases this with h | h | h | h
      · exact Sum.inl_ne_inr h
      · exact p3 (Sum.inl_injective h)
      · exact p4 (Sum.inl_injective h)
      · exact p5 (Sum.inl_injective h)
    · exfalso
      have := orbit_back _ q' _ _ hq4 (hS2 _ hy) (hS2 _ hx)
      rw [c5, C1, D1] at this
      rcases this with h | h | h | h
      · exact absurd (Sum.inr_injective h) (by decide)
      · exact Sum.inr_ne_inl h
      · exact Sum.inr_ne_inl h
      · exact Sum.inr_ne_inl h

theorem tri_nodiag {k : ℕ} (α : Gluing k) {x y : α.D} (h : Tri α x) : ¬ α.IsDiagonal x y := by
  rintro ⟨⟨m, hm⟩, -, h1, h2, h3⟩
  have : ∀ m : ℕ, α.next^[m] x = x ∨ α.next^[m] x = α.next x ∨ α.next^[m] x = α.next (α.next x) := by
    intro m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h <;> rw [h]
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ‹Tri α x›
  rcases this m with h' | h' | h' <;> rw [hm] at h'
  · exact h1 h'.symm
  · exact h2 h'.symm
  · apply h3; rw [h']; exact h

theorem iter_range {D : Type} (N : D → D) {m : ℕ} [NeZero m] (u : Fin m → D) (hu1 : ∀ i, N (u i) = u (i + 1))
    (i : Fin m) (t : ℕ) : ∃ j, N^[t] (u i) = u j := by
  induction t with
  | zero => exact ⟨i, rfl⟩
  | succ t ih =>
    obtain ⟨j, hj⟩ := ih
    exact ⟨j + 1, by rw [Function.iterate_succ_apply', hj, hu1]⟩

theorem f4a : ∀ i : Fin 4, i + 1 + 1 + 1 + 1 = i := by decide
theorem f4b : ∀ i : Fin 4, i ≠ i + 2 := by decide
theorem f4c : ∀ i : Fin 4, i + 1 ≠ i + 2 := by decide
theorem f4d : ∀ i : Fin 4, i + 2 + 1 ≠ i := by decide
theorem f4e : ∀ i j : Fin 4, i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
    (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by decide
theorem f5b : ∀ i : Fin 5, i ≠ i + 2 := by decide
theorem f5c : ∀ i : Fin 5, i + 1 ≠ i + 2 := by decide
theorem f5d : ∀ i : Fin 5, i + 2 + 1 ≠ i := by decide
theorem f5e : ∀ i j : Fin 5, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → j = i + 2 ∨ i = j + 2 := by decide

theorem cocycle_A {k : ℕ} (α : Gluing k) (hN : Function.Injective α.next) (u v : Fin 4 → α.D)
    (hu : Function.Injective u) (hu1 : ∀ i, α.next (u i) = u (i + 1))
    (hv : Function.Injective v) (hv1 : ∀ i, α.next (v i) = v (i + 1))
    (huv : ∀ i j, u i ≠ v j) (hall : ∀ x, x ∈ Set.range u ∨ x ∈ Set.range v ∨ Tri α x) :
    stsL k (boundary k (Finsupp.single ⟦α⟧ 1)) = 0 := by
  have half : ∀ (u v : Fin 4 → α.D), Function.Injective u → (∀ i, α.next (u i) = u (i + 1)) →
      Function.Injective v → (∀ i, α.next (v i) = v (i + 1)) → (∀ i j, u i ≠ v j) →
      (∀ x, x ∈ Set.range u ∨ x ∈ Set.range v ∨ Tri α x) →
      sts (α.cut (u 0) (u 2)) = (Nat.card {l : α.D → ZMod 2 // Base α (Set.range u) l ∧
        l (u 0) + l (u 1) + l (u 2) + l (u 3) = 0} : ZMod 2) := by
    intro u v hu hu1 hv hv1 huv hall
    refine sts_cut_A α hN u hu hu1 ?_ ⟨v 0, ?_, ?_, ?_⟩
    · intro x hx ht
      rcases hall x with h | ⟨i, rfl⟩ | h
      · exact absurd h hx
      · rw [hv1, hv1, hv1, hv1, f4a]
      · exact absurd h ht
    · rintro ⟨i, hi⟩; exact huv _ _ hi
    · unfold Tri; rw [hv1, hv1, hv1]; exact fun h => absurd (hv h) (by decide)
    · intro x hx ht
      rcases hall x with h | ⟨i, rfl⟩ | h
      · exact absurd h hx
      · fin_cases i
        · exact ⟨0, rfl⟩
        · exact ⟨1, hv1 0⟩
        · exact ⟨2, (congrArg _ (hv1 0)).trans (hv1 1)⟩
        · exact ⟨3, (congrArg _ ((congrArg _ (hv1 0)).trans (hv1 1))).trans (hv1 2)⟩
      · exact absurd h ht
  have eq2 : ∀ (u v : Fin 4 → α.D), Function.Injective u → (∀ i, α.next (u i) = u (i + 1)) →
      Function.Injective v → (∀ i, α.next (v i) = v (i + 1)) → (∀ i j, u i ≠ v j) →
      (∀ x, x ∈ Set.range u ∨ x ∈ Set.range v ∨ Tri α x) →
      sts (α.cut (u 0) (u 2)) = sts (α.cut (u 1) (u 3)) := by
    intro u v hu hu1 hv hv1 huv hall
    have hr : Set.range (fun i => u (i + 1)) = Set.range u := (Equiv.addRight (1 : Fin 4)).surjective.range_comp u
    have h2 := half (fun i => u (i + 1)) v (fun i j h => add_right_cancel (hu h)) (fun i => hu1 _) hv hv1
      (fun i j => huv _ _) (by rw [hr]; exact hall)
    rw [half u v hu hu1 hv hv1 huv hall]
    refine Eq.trans ?_ h2.symm
    rw [hr]
    congr 1
    refine Nat.card_congr (Equiv.subtypeEquivRight fun l => and_congr Iff.rfl ?_)
    show _ ↔ l (u 1) + l (u 2) + l (u 3) + l (u 0) = 0
    rw [show l (u 1) + l (u 2) + l (u 3) + l (u 0) = l (u 0) + l (u 1) + l (u 2) + l (u 3) by ring]
  have ne : ∀ i j : Fin 4, i ≠ j → u i ≠ u j := fun i j h h' => h (hu h')
  have ne' : ∀ i j : Fin 4, i ≠ j → v i ≠ v j := fun i j h h' => h (hv h')
  have dg : ∀ (u : Fin 4 → α.D), Function.Injective u → (∀ i, α.next (u i) = u (i + 1)) → ∀ i,
      α.IsDiagonal (u i) (u (i + 2)) := by
    intro u hu hu1 i
    refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩, ?_, ?_, ?_⟩
    · show α.next (α.next (u i)) = _
      rw [hu1, hu1]; congr 1; revert i; decide
    · show α.next (α.next (u (i + 2))) = _
      rw [hu1, hu1]; congr 1; revert i; decide
    · exact fun h => f4b i (hu h)
    · rw [hu1]; exact fun h => f4c i (hu h)
    · rw [hu1]; exact fun h => f4d i (hu h)
  have dgs : ∀ (u : Fin 4 → α.D), Function.Injective u → (∀ i, α.next (u i) = u (i + 1)) → ∀ i y,
      α.IsDiagonal (u i) y → s(u 0, u 2) = s(u i, y) ∨ s(u 1, u 3) = s(u i, y) := by
    intro u hu hu1 i y h
    obtain ⟨t, ht⟩ := h.1
    obtain ⟨j, hj⟩ := iter_range α.next u hu1 i t
    have hy : y = u j := ht.symm.trans hj
    subst hy
    obtain ⟨-, -, h1, h2, h3⟩ := h
    rw [hu1] at h2 h3
    have h1 : i ≠ j := fun h => h1 (congrArg u h)
    have h2 : i + 1 ≠ j := fun h => h2 (congrArg u h)
    have h3 : j + 1 ≠ i := fun h => h3 (congrArg u h)
    have : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := f4e i j h1 h2 h3
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inl Sym2.eq_swap
    · exact Or.inr rfl
    · exact Or.inr Sym2.eq_swap
  rw [boundary_param α (ι := Fin 4) ![u 0, u 1, v 0, v 1] ![u 2, u 3, v 2, v 3]]
  · rw [map_sum, Fin.sum_univ_four]
    simp only [stsL_mk]
    show sts (α.cut (u 0) (u 2)) + sts (α.cut (u 1) (u 3)) + sts (α.cut (v 0) (v 2)) + sts (α.cut (v 1) (v 3)) = 0
    rw [eq2 u v hu hu1 hv hv1 huv hall, eq2 v u hv hv1 hu hu1 (fun i j h => huv _ _ h.symm)
      (fun x => by rcases hall x with h | h | h; exacts [Or.inr (Or.inl h), Or.inl h, Or.inr (Or.inr h)])]
    have : ∀ a b : ZMod 2, a + a + b + b = 0 := by decide
    exact this _ _
  · intro i
    fin_cases i
    · exact dg u hu hu1 0
    · exact dg u hu hu1 1
    · exact dg v hv hv1 0
    · exact dg v hv hv1 1
  · intro i j hij
    have := Sym2.eq_iff.1 hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; rcases this with ⟨h, h'⟩ | ⟨h, h'⟩)
    all_goals first
      | exact huv _ _ h
      | exact huv _ _ h.symm
      | exact absurd (hu h) (by decide)
      | exact absurd (hv h) (by decide)
  · intro x y h
    rcases hall x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ht
    · rcases dgs u hu hu1 i y h with h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · rcases dgs v hv hv1 i y h with h | h
      · exact ⟨2, h⟩
      · exact ⟨3, h⟩
    · exact absurd h (tri_nodiag α ht)

theorem card_cast {D : Type} [Finite D] (p : (D → ZMod 2) → Prop) [Fintype (D → ZMod 2)] [DecidablePred p] :
    ((Nat.card {l : D → ZMod 2 // p l} : ℕ) : ZMod 2) = ∑ l : D → ZMod 2, if p l then 1 else 0 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  push_cast; rfl

theorem cocycle_B {k : ℕ} (α : Gluing k) (hN : Function.Injective α.next) (u : Fin 5 → α.D)
    (hu : Function.Injective u) (hu1 : ∀ i, α.next (u i) = u (i + 1))
    (hall : ∀ x, x ∈ Set.range u ∨ Tri α x) :
    stsL k (boundary k (Finsupp.single ⟦α⟧ 1)) = 0 := by
  classical
  haveI := α.fin
  haveI : Fintype α.D := Fintype.ofFinite _
  have h1 : ∀ i, sts (α.cut (u i) (u (i + 2))) = ∑ l : α.D → ZMod 2, if (Base α (Set.range u) l ∧
      (l (u i) + l (u (i + 1)) = 1 ∧ l (u (i + 2)) = 1 ∧ l (u (i + 3)) = 1 ∧ l (u (i + 4)) = 1)) then 1 else 0 := by
    intro i
    have hr : Set.range (fun j => u (i + j)) = Set.range u := (Equiv.addLeft i).surjective.range_comp u
    have := sts_cut_B α hN (fun j => u (i + j)) (fun a b h => add_left_cancel (hu h))
      (fun j => by rw [hu1, add_assoc])
      (by intro x hx; rw [hr] at hx; exact (hall x).resolve_left hx)
    rw [hr] at this
    simp only [add_zero] at this
    rw [this, card_cast]
  rw [boundary_param α (ι := Fin 5) u (fun i => u (i + 2))]
  · rw [map_sum]
    simp only [stsL_mk, h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hb : Base α (Set.range u) l
    · simp only [hb, true_and]
      have key : ∀ v : Fin 5 → ZMod 2, ∑ i : Fin 5, (if (v i + v (i + 1) = 1 ∧ v (i + 2) = 1 ∧ v (i + 3) = 1 ∧
          v (i + 4) = 1) then (1 : ZMod 2) else 0) = 0 := by decide
      exact key (fun i => l (u i))
    · simp [hb]
  · intro i
    refine ⟨⟨2, ?_⟩, ⟨3, ?_⟩, ?_, ?_, ?_⟩
    · show α.next (α.next (u i)) = _
      rw [hu1, hu1]; congr 1; revert i; decide
    · show α.next (α.next (α.next (u (i + 2)))) = _
      rw [hu1, hu1, hu1]; congr 1; revert i; decide
    · exact fun h => f5b i (hu h)
    · rw [hu1]; exact fun h => f5c i (hu h)
    · rw [hu1]; exact fun h => f5d i (hu h)
  · intro i j hij
    have h2 : (i = j ∧ i + 2 = j + 2) ∨ (i = j + 2 ∧ i + 2 = j) := by
      rcases Sym2.eq_iff.1 hij with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl ⟨hu h, hu h'⟩
      · exact Or.inr ⟨hu h, hu h'⟩
    clear hij
    revert i j; decide
  · intro x y h
    rcases hall x with ⟨i, rfl⟩ | ht
    · obtain ⟨t, ht⟩ := h.1
      obtain ⟨j, hj⟩ := iter_range α.next u hu1 i t
      have hy : y = u j := ht.symm.trans hj
      subst hy
      obtain ⟨-, -, h1, h2, h3⟩ := h
      rw [hu1] at h2 h3
      have h1 : i ≠ j := fun h => h1 (congrArg u h)
      have h2 : i + 1 ≠ j := fun h => h2 (congrArg u h)
      have h3 : j + 1 ≠ i := fun h => h3 (congrArg u h)
      have : j = i + 2 ∨ i = j + 2 := f5e i j h1 h2 h3
      rcases this with rfl | rfl
      · exact ⟨i, rfl⟩
      · exact ⟨j, Sym2.eq_swap⟩
    · exact absurd h (tri_nodiag α ht)

theorem cocycle {k : ℕ} (α : Gluing k) (hP : α.IsPolygonal) :
    stsL k (boundary k (Finsupp.single ⟦α⟧ 1)) = 0 := by
  have hN := hP.1.1
  have hn := hP.2.1
  by_cases hex : ∃ d e, α.IsDiagonal d e ∧ Str (α.cut d e)
  · obtain ⟨d, e, hD, hS⟩ := hex
    rcases struct α hP d e hD hS with ⟨h4, -, q, q4, hq, hall⟩ | ⟨a, h5, -, hall⟩
    · obtain ⟨u, hu, hu1, hu0, hu2⟩ := orb4 α.next hN (fun d => (hn d).1) (fun d => (hn d).2) d h4
      obtain ⟨v, hv, hv1, hv0, hv2⟩ := orb4 α.next hN (fun d => (hn d).1) (fun d => (hn d).2) q q4
      have u1 : u 1 = α.next d := by rw [← hu0, hu1]; rfl
      have u3 : u 3 = α.next (α.next (α.next d)) := by rw [← hu2, hu1]; rfl
      have v1 : v 1 = α.next q := by rw [← hv0, hv1]; rfl
      have v3 : v 3 = α.next (α.next (α.next q)) := by rw [← hv2, hv1]; rfl
      have hqu : ∀ i, v 0 ≠ u i := by
        intro i
        rw [hv0]
        fin_cases i
        · show q ≠ u 0; rw [hu0]; exact hq.1
        · show q ≠ u 1; rw [u1]; exact hq.2.1
        · show q ≠ u 2; rw [hu2]; exact hq.2.2.1
        · show q ≠ u 3; rw [u3]; exact hq.2.2.2
      have back : ∀ i j, v (j + 1) = u i → v j = u (i - 1) := by
        intro i j h
        apply hN
        rw [hv1, hu1, h, sub_add_cancel]
      refine cocycle_A α hN u v hu hu1 hv hv1 ?_ ?_
      · intro i j h
        have h := h.symm
        fin_cases j
        · exact hqu _ h
        · exact hqu _ (back _ 0 h)
        · exact hqu _ (back _ 0 (back _ 1 h))
        · exact hqu _ (back _ 0 (back _ 1 (back _ 2 h)))
      · intro x
        rcases hall x with (h | h | h | h) | (h | h | h | h) | h
        · exact Or.inl ⟨0, hu0.trans h.symm⟩
        · exact Or.inl ⟨1, u1.trans h.symm⟩
        · exact Or.inl ⟨2, hu2.trans h.symm⟩
        · exact Or.inl ⟨3, u3.trans h.symm⟩
        · exact Or.inr (Or.inl ⟨0, hv0.trans h.symm⟩)
        · exact Or.inr (Or.inl ⟨1, v1.trans h.symm⟩)
        · exact Or.inr (Or.inl ⟨2, hv2.trans h.symm⟩)
        · exact Or.inr (Or.inl ⟨3, v3.trans h.symm⟩)
        · exact Or.inr (Or.inr h)
    · obtain ⟨u, hu, hu1, hu0, hu2⟩ := orb5 α.next hN (fun d => (hn d).1) (fun d => (hn d).2) a h5
      have u1 : u 1 = α.next a := by rw [← hu0, hu1]; rfl
      have u3 : u 3 = α.next (α.next (α.next a)) := by rw [← hu2, hu1]; rfl
      have u4 : u 4 = α.next (α.next (α.next (α.next a))) := by rw [← u3, hu1]; rfl
      refine cocycle_B α hN u hu hu1 ?_
      intro x
      rcases hall x with (h | h | h | h | h) | h
      · exact Or.inl ⟨0, hu0.trans h.symm⟩
      · exact Or.inl ⟨1, u1.trans h.symm⟩
      · exact Or.inl ⟨2, hu2.trans h.symm⟩
      · exact Or.inl ⟨3, u3.trans h.symm⟩
      · exact Or.inl ⟨4, u4.trans h.symm⟩
      · exact Or.inr h
  · haveI := α.fin
    rw [boundary_mk]
    refine ((stsL k).toAddMonoidHom.map_finsum_mem (fun z => face α z) (Set.toFinite (diags α))).trans ?_
    refine finsum_mem_eq_zero_of_forall_eq_zero ?_
    rintro _ ⟨d, e, rfl, h⟩
    show stsL k (face α s(d, e)) = 0
    rw [face_mk α h.2.2.1, stsL_mk, sts, if_neg (fun h' => hex ⟨d, e, h, h'⟩)]

theorem tri_strip {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (a : (strip w i).D) :
    Tri (strip w i) a ↔ w a.1.1 ≠ .S := by
  obtain ⟨⟨n, s⟩, h⟩ := a
  have h1 : Tri (strip w i) ⟨(n, s), h⟩ ↔ (w n).next ((w n).next ((w n).next s)) = s := by
    constructor
    · intro h'; exact congrArg (fun z => z.1.2) h'
    · intro h'; exact Subtype.ext (Prod.ext rfl h')
  rw [h1]
  show _ ↔ w n ≠ .S
  have kR : ∀ s : Fin 6, Filling.next .R (Filling.next .R (Filling.next .R s)) = s := by decide
  have kL : ∀ s : Fin 6, Filling.next .L (Filling.next .L (Filling.next .L s)) = s := by decide
  have kS : ∀ s : Fin 6, s.val < 4 → Filling.next .S (Filling.next .S (Filling.next .S s)) ≠ s := by decide
  cases hw : w n
  · exact ⟨fun _ => by simp, fun _ => kR s⟩
  · exact ⟨fun _ => by simp, fun _ => kL s⟩
  · exact ⟨fun h' => absurd h' (kS s (h.resolve_right (by simp [hw]))), fun h' => absurd rfl h'⟩

theorem nt_mk {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i n : ZMod k) (s : Fin 6)
    (h : s.val < 4 ∨ w n ≠ .S) (hw : w n = .S) : ¬ Tri (strip w i) ⟨(n, s), h⟩ :=
  fun h' => (tri_strip w i _).1 h' hw

theorem t_mk {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i n : ZMod k) (s : Fin 6)
    (h : s.val < 4 ∨ w n ≠ .S) (hw : w n ≠ .S) : Tri (strip w i) ⟨(n, s), h⟩ :=
  (tri_strip w i _).2 hw

theorem word_S {k : ℕ} [NeZero k] {j : ℕ} (hj : j < k) (n : ZMod k) : word k j n = .S ↔ n = (j : ZMod k) := by
  rw [← val_eq hj]
  constructor
  · intro h
    by_contra h'
    unfold word at h
    rw [if_neg h'] at h
    split_ifs at h
  · intro h
    unfold word
    rw [if_neg (by omega), if_pos h]

theorem str_strip {k : ℕ} [NeZero k] {j : ℕ} (hj : j < k) (i : ZMod k) : Str (strip (word k j) i) := by
  have hw : word k j (j : ZMod k) = .S := (word_S hj _).2 rfl
  have nt : ∀ a : (strip (word k j) i).D, ¬ Tri (strip (word k j) i) a → a.1.1 = (j : ZMod k) ∧ a.1.2.val < 4 := by
    intro a ha
    rw [tri_strip, not_not] at ha
    exact ⟨(word_S hj _).1 ha, a.2.resolve_right (fun h => h ha)⟩
  have k4 : ∀ s : Fin 6, s.val < 4 →
      Filling.next .S (Filling.next .S (Filling.next .S (Filling.next .S s))) = s := by decide
  have k5 : ∀ s : Fin 6, s.val < 4 → ∃ m < 4, (Filling.next .S)^[m] 0 = s := by decide
  constructor
  · intro a ha
    obtain ⟨⟨n, s⟩, h⟩ := a
    obtain ⟨h1, h2⟩ := nt _ ha
    simp only at h1 h2
    subst h1
    refine Subtype.ext (Prod.ext rfl ?_)
    show (word k j (j : ZMod k)).next ((word k j (j : ZMod k)).next ((word k j (j : ZMod k)).next
      ((word k j (j : ZMod k)).next s))) = s
    rw [hw]; exact k4 s h2
  · refine ⟨⟨((j : ZMod k), 0), Or.inl (by simp)⟩, ?_, ?_⟩
    · exact nt_mk _ _ _ _ _ hw
    · intro a ha
      obtain ⟨⟨n, s⟩, h⟩ := a
      obtain ⟨h1, h2⟩ := nt _ ha
      simp only at h1 h2
      subst h1
      obtain ⟨m, -, hm⟩ := k5 s h2
      refine ⟨m, Subtype.ext ((strip_iter _ _ _ _).trans (Prod.ext rfl ?_))⟩
      show ((word k j (j : ZMod k)).next)^[m] 0 = s
      rw [hw]; exact hm

theorem lab_strip_ne {k : ℕ} [NeZero k] {j : ℕ} (hj : j < k) (i : ZMod k)
    (l : (strip (word k j) i).D → ZMod 2) (hl : Lab (strip (word k j) i) l) : j = 0 ∧ i = 0 := by
  have hw : word k j (j : ZMod k) = .S := (word_S hj _).2 rfl
  obtain ⟨⟨-, h1, h2⟩, -, h3⟩ := hl
  have e1 := h1 (j : ZMod k)
  rw [h3 _ (by rw [tri_strip, not_not]; exact hw)] at e1
  have e2 := h2 ((j : ZMod k) + i)
  rw [h3 _ (by
    rw [tri_strip, not_not]
    show word k j ((j : ZMod k) + i - i) = .S
    rw [add_sub_cancel_right]; exact hw)] at e2
  have j0 : (j : ZMod k) = 0 := by
    by_contra h; rw [if_neg h] at e1; exact absurd e1 (by decide)
  have i0 : (j : ZMod k) + i = 0 := by
    by_contra h; rw [if_neg h] at e2; exact absurd e2 (by decide)
  refine ⟨?_, ?_⟩
  · have := (val_eq hj (0 : ZMod k)).2 j0.symm
    simpa using this.symm
  · rw [j0, zero_add] at i0; exact i0

theorem lab_strip_unique {k : ℕ} [NeZero k] : Nat.card {l // Lab (strip (word k 0) 0) l} = 1 := by
  have hk : 0 < k := NeZero.pos k
  have hw0 : word k 0 0 = .S := (word_S hk _).2 (by simp)
  have hwn : ∀ n : ZMod k, n ≠ 0 → word k 0 n = .L := by
    intro n hn
    have : n.val ≠ 0 := fun h => hn ((ZMod.val_eq_zero n).1 h)
    simp [word, this]
  have hmem : ∀ n : ZMod k, n ≠ 0 → ∀ s : Fin 6, s.val < 4 ∨ word k 0 n ≠ .S := fun n hn s =>
    Or.inr (by rw [hwn n hn]; simp)
  rw [Nat.card_eq_one_iff_exists]
  let l0 : (strip (word k 0) 0).D → ZMod 2 := fun a =>
    if a.1.2 = 0 ∨ a.1.2 = 2 then (if a.1.1 = 0 then 1 else 0) else 1
  refine ⟨⟨l0, ?_⟩, ?_⟩
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨⟨n, s⟩, h⟩
      fin_cases s <;> simp [l0, strip]
    · intro j; simp [l0, strip]
    · intro j; simp [l0, strip]
    · rintro ⟨⟨n, s⟩, h⟩ ht
      have ht : word k 0 n ≠ .S := (tri_strip _ _ _).1 ht
      have hn : n ≠ 0 := fun h' => ht (by rw [h']; exact hw0)
      have e : ∀ s', (word k 0 n).next s' = Filling.next .L s' := by intro s'; rw [hwn n hn]
      show l0 ⟨(n, s), h⟩ + l0 ⟨(n, (word k 0 n).next s), _⟩ + l0 ⟨(n, (word k 0 n).next ((word k 0 n).next s)), _⟩ = 0
      simp only [l0, e, if_neg hn]
      clear * -
      revert s; decide
    · rintro ⟨⟨n, s⟩, h⟩ ht
      have ht : word k 0 n = .S := by
        by_contra h'; exact ht (t_mk _ _ _ _ _ h')
      have hn : n = 0 := by simpa using (word_S hk n).1 ht
      simp [l0, hn]
  · rintro ⟨l, ⟨h1, h2, h3⟩, h4, h5⟩
    apply Subtype.ext
    have h3' : ∀ n : ZMod k, ∀ h, l ⟨(n, 2), h⟩ = if n = 0 then 1 else 0 := by
      intro n h
      have := h3 n
      rw [← this]; congr 1
      exact Subtype.ext (Prod.ext (sub_zero n).symm rfl)
    have h2' : ∀ n : ZMod k, ∀ h, l ⟨(n, 0), h⟩ = if n = 0 then 1 else 0 := fun n h => h2 n
    have h0 : ∀ s h, l ⟨((0 : ZMod k), s), h⟩ = 1 := fun s h => h5 _ (nt_mk _ _ _ _ _ hw0)
    have ar : ∀ a b : ZMod 2, a = 1 → a + 0 + b = 0 → b = 1 := by decide
    have ar' : ∀ a b : ZMod 2, b = 1 → a + 0 + b = 0 → a = 1 := by decide
    have step : ∀ n : ZMod k, ∀ hn : n ≠ 0, l ⟨(n, 3), hmem n hn 3⟩ = 1 →
        l ⟨(n, 5), hmem n hn 5⟩ = 1 ∧ l ⟨(n, 4), hmem n hn 4⟩ = 1 ∧ l ⟨(n, 1), hmem n hn 1⟩ = 1 := by
      intro n hn h
      have a1 := h4 ⟨(n, 3), hmem n hn 3⟩ (t_mk _ _ _ _ _ (by rw [hwn n hn]; simp))
      have a2 := h4 ⟨(n, 1), hmem n hn 1⟩ (t_mk _ _ _ _ _ (by rw [hwn n hn]; simp))
      have b1 : (strip (word k 0) 0).next ⟨(n, 3), hmem n hn 3⟩ = ⟨(n, 0), hmem n hn 0⟩ :=
        Subtype.ext (Prod.ext rfl (show (word k 0 n).next 3 = 0 by rw [hwn n hn]; rfl))
      have b2 : (strip (word k 0) 0).next ⟨(n, 0), hmem n hn 0⟩ = ⟨(n, 5), hmem n hn 5⟩ :=
        Subtype.ext (Prod.ext rfl (show (word k 0 n).next 0 = 5 by rw [hwn n hn]; rfl))
      have b3 : (strip (word k 0) 0).next ⟨(n, 1), hmem n hn 1⟩ = ⟨(n, 2), hmem n hn 2⟩ :=
        Subtype.ext (Prod.ext rfl (show (word k 0 n).next 1 = 2 by rw [hwn n hn]; rfl))
      have b4 : (strip (word k 0) 0).next ⟨(n, 2), hmem n hn 2⟩ = ⟨(n, 4), hmem n hn 4⟩ :=
        Subtype.ext (Prod.ext rfl (show (word k 0 n).next 2 = 4 by rw [hwn n hn]; rfl))
      rw [b1, b2, h2', if_neg hn] at a1
      rw [b3, b4, h3', if_neg hn] at a2
      have c5 := ar _ _ h a1
      have c4 : l ⟨(n, 4), hmem n hn 4⟩ = 1 := (h1 ⟨(n, 5), hmem n hn 5⟩).trans c5
      exact ⟨c5, c4, ar' _ _ c4 a2⟩
    have v3 : ∀ m : ℕ, ∀ h, l ⟨((m : ZMod k), 3), h⟩ = 1 := by
      intro m
      induction m with
      | zero =>
        intro h
        have : ∀ n : ZMod k, n = 0 → ∀ h, l ⟨(n, 3), h⟩ = 1 := by rintro n rfl h; exact h0 _ _
        exact this _ (by simp) h
      | succ m ih =>
        intro h
        have e1 : l ⟨((m : ZMod k), 1), Or.inl (by simp)⟩ = 1 := by
          by_cases hn : (m : ZMod k) = 0
          · have : ∀ n : ZMod k, n = 0 → ∀ h, l ⟨(n, 1), h⟩ = 1 := by rintro n rfl h; exact h0 _ _
            exact this _ hn _
          · exact (step _ hn (ih _)).2.2
        have e2 := (h1 ⟨((m : ZMod k), 1), Or.inl (by simp)⟩).trans e1
        rw [← e2]
        congr 1
        exact Subtype.ext (Prod.ext (by show ((m + 1 : ℕ) : ZMod k) = (m : ZMod k) + 1; push_cast; rfl) rfl)
    have v3' : ∀ n : ZMod k, ∀ h, l ⟨(n, 3), h⟩ = 1 := by
      intro n h
      have : ∀ n' : ZMod k, n' = n → ∀ h', l ⟨(n', 3), h'⟩ = 1 → l ⟨(n, 3), h⟩ = 1 := by
        rintro n' rfl h' e; exact e
      exact this ((n.val : ℕ) : ZMod k) (ZMod.natCast_zmod_val n) (Or.inl (by simp)) (v3 _ _)
    funext a
    obtain ⟨⟨n, s⟩, h⟩ := a
    show l ⟨(n, s), h⟩ = l0 ⟨(n, s), h⟩
    by_cases hn : n = 0
    · subst hn; rw [h0]; simp [l0]
    · have := step n hn (v3' n _)
      fin_cases s
      · exact (h2' n h).trans (by simp [l0])
      · exact this.2.2.trans (by simp [l0])
      · exact (h3' n h).trans (by simp [l0])
      · exact (v3' n h).trans (by simp [l0])
      · exact this.2.1.trans (by simp [l0])
      · exact this.1.trans (by simp [l0])

theorem sts_strip {k : ℕ} [NeZero k] {j : ℕ} (hj : j < k) (i : ZMod k) :
    sts (strip (word k j) i) = if j = 0 ∧ i = 0 then 1 else 0 := by
  rw [sts, if_pos (str_strip hj i)]
  by_cases h : j = 0 ∧ i = 0
  · rw [if_pos h]; obtain ⟨rfl, rfl⟩ := h
    rw [lab_strip_unique]; rfl
  · rw [if_neg h]
    have : IsEmpty {l // Lab (strip (word k j) i) l} := ⟨fun l => h (lab_strip_ne hj i l.1 l.2)⟩
    rw [Nat.card_of_isEmpty]; rfl

theorem sts_cycle (k : ℕ) [NeZero k] : stsL k (bvCycle k) = 1 := by
  rw [bvCycle_eq, map_sum, Finset.sum_eq_single (0 : ZMod k)]
  · rw [cA, map_sum, Finset.sum_eq_single 0]
    · rw [st, stsL_mk, sts_strip (NeZero.pos k), if_pos ⟨rfl, rfl⟩]
    · intro j hj h
      rw [st, stsL_mk, sts_strip (Finset.mem_range.1 hj), if_neg (fun h' => h h'.1)]
    · intro h; exact absurd (Finset.mem_range.2 (NeZero.pos k)) h
  · intro i _ hi
    rw [cA, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [st, stsL_mk, sts_strip (Finset.mem_range.1 hj), if_neg (fun h' => hi h'.2)]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem cocycle_good {k : ℕ} (b : Chain k) (hb : b ∈ good k) : stsL k (boundary k b) = 0 := by
  have h1 : b = b.sum fun q x => x • (Finsupp.single q 1 : Chain k) := by
    conv_lhs => rw [← Finsupp.sum_single b]
    refine Finsupp.sum_congr fun q _ => ?_
    simp
  rw [h1, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun q hq => ?_
  obtain ⟨α, hα, rfl⟩ := (good_iff b).1 hb q hq
  rw [map_smul, map_smul, cocycle α hα, smul_zero]


theorem card_quot {D W : Type} (r : D → D → Prop) (f : D → W) (g : W → D) (h1 : ∀ a b, r a b → f a = f b)
    (h2 : ∀ w, f (g w) = w) (h3 : ∀ a, Quot.mk r a = Quot.mk r (g (f a))) : Nat.card (Quot r) = Nat.card W :=
  Nat.card_congr ⟨Quot.lift f h1, fun w => Quot.mk r (g w), by rintro ⟨a⟩; exact (h3 a).symm, h2⟩

theorem quot_map {D E : Type} (r : D → D → Prop) (r' : E → E → Prop) (φ : D → E)
    (h : ∀ a b, r a b → Quot.mk r' (φ a) = Quot.mk r' (φ b)) {a b : D} (e : Quot.mk r a = Quot.mk r b) :
    Quot.mk r' (φ a) = Quot.mk r' (φ b) :=
  congrArg (Quot.lift (fun a => Quot.mk r' (φ a)) h) e

/-- initial vertex of a side of a filled square -/
def sv {k : ℕ} (i : ZMod k) (n : ZMod k) : Filling → Fin 6 → ZMod k × Bool
  | .L => ![(n, false), (n + 1, false), (n + 1 + i, true), (n + i, true), (n + i, true), (n + 1, false)]
  | _ => ![(n, false), (n + 1, false), (n + 1 + i, true), (n + i, true), (n + 1 + i, true), (n, false)]

/-- terminal vertex of a side of a filled square -/
def ev {k : ℕ} (i : ZMod k) (n : ZMod k) : Filling → Fin 6 → ZMod k × Bool
  | .L => ![(n + 1, false), (n + 1 + i, true), (n + i, true), (n, false), (n + 1, false), (n + i, true)]
  | _ => ![(n + 1, false), (n + 1 + i, true), (n + i, true), (n, false), (n, false), (n + 1 + i, true)]

theorem sv_next {k : ℕ} (i n : ZMod k) (t : Filling) (s : Fin 6) (h : s.val < 4 ∨ t ≠ .S) :
    sv i n t (t.next s) = ev i n t s := by
  cases t
  · fin_cases s <;> rfl
  · fin_cases s <;> rfl
  · have h := h.resolve_right (by simp)
    fin_cases s <;> first | rfl | (exfalso; revert h; decide)

/-- initial vertex of a side of a strip -/
def vf {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (a : (strip w i).D) : ZMod k × Bool :=
  sv i a.1.1 (w a.1.1) a.1.2

/-- a side of a strip with given initial vertex -/
def vg {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (v : ZMod k × Bool) : (strip w i).D :=
  if v.2 then ⟨(v.1 - 1 - i, 2), Or.inl (by simp)⟩ else ⟨(v.1, 0), Or.inl (by simp)⟩

theorem vf_glue {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (a : (strip w i).D)
    (ha : (strip w i).glue a ≠ a) : vf w i a = vf w i ((strip w i).next ((strip w i).glue a)) := by
  refine Eq.trans ?_ (sv_next i _ _ _ ((strip w i).glue a).2).symm
  obtain ⟨⟨n, s⟩, h⟩ := a
  have st : ∀ (t : Filling) (n : ZMod k), sv i n t 1 = (n + 1, false) ∧ sv i n t 3 = (n + i, true) ∧
      ev i n t 3 = (n, false) ∧ ev i n t 1 = (n + 1 + i, true) := by
    intro t n; cases t <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have st' : ∀ (t : Filling) (n : ZMod k), sv i n t 4 = ev i n t 5 ∧ sv i n t 5 = ev i n t 4 := by
    intro t n; cases t <;> exact ⟨rfl, rfl⟩
  fin_cases s
  · exact absurd rfl ha
  · show sv i n (w n) 1 = ev i (n + 1) (w (n + 1)) 3
    rw [(st _ _).1, (st _ _).2.2.1]
  · exact absurd rfl ha
  · show sv i n (w n) 3 = ev i (n - 1) (w (n - 1)) 1
    rw [(st _ _).2.1, (st _ _).2.2.2, sub_add_cancel]
  · exact (st' _ _).1
  · exact (st' _ _).2

theorem vf_vg {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (v : ZMod k × Bool) :
    vf w i (vg w i v) = v := by
  obtain ⟨v, b⟩ := v
  have s0 : ∀ t n, sv i n t 0 = (n, false) := by intro t n; cases t <;> rfl
  have s2 : ∀ t n, sv i n t 2 = (n + 1 + i, true) := by intro t n; cases t <;> rfl
  cases b
  · exact s0 _ _
  · refine (s2 _ _).trans ?_
    show (v - 1 - i + 1 + i, true) = (v, true)
    congr 1; ring

theorem start_step {k : ℕ} (α : Gluing k) (a b : α.D) (h : α.glue a ≠ a) (h' : α.next (α.glue a) = b) :
    α.start a = α.start b := Quot.sound ⟨h, h'.symm⟩

theorem start_vg {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (a : (strip w i).D) :
    (strip w i).start a = (strip w i).start (vg w i (vf w i a)) := by
  have sec : ∀ a b : (strip w i).D, a.1.2 ≠ b.1.2 → a ≠ b := fun a b h h' => h (congrArg (fun z => z.1.2) h')
  have V1 : ∀ n h h', (strip w i).start ⟨(n, 1), h⟩ = (strip w i).start ⟨(n + 1, 0), h'⟩ := by
    intro n h h'
    have e1 : ∀ s hs, (w (n + 1)).next 3 = s → (strip w i).start ⟨(n, 1), h⟩ = (strip w i).start ⟨(n + 1, s), hs⟩ :=
      fun s hs e => start_step _ _ _ (sec _ _ (show (3 : Fin 6) ≠ 1 by decide)) (Subtype.ext (Prod.ext rfl e))
    cases hw : w (n + 1)
    · have hm : ∀ s : Fin 6, s.val < 4 ∨ w (n + 1) ≠ .S := fun s => Or.inr (by rw [hw]; simp)
      refine (e1 5 (hm 5) (by rw [hw]; rfl)).trans ?_
      exact start_step _ _ _ (sec _ _ (show (4 : Fin 6) ≠ 5 by decide))
        (Subtype.ext (Prod.ext rfl (show (w (n + 1)).next 4 = 0 by rw [hw]; rfl)))
    · exact e1 0 h' (by rw [hw]; rfl)
    · exact e1 0 h' (by rw [hw]; rfl)
  have V3 : ∀ n h h', (strip w i).start ⟨(n, 3), h⟩ = (strip w i).start ⟨(n - 1, 2), h'⟩ := by
    intro n h h'
    have e1 : ∀ s hs, (w (n - 1)).next 1 = s → (strip w i).start ⟨(n, 3), h⟩ = (strip w i).start ⟨(n - 1, s), hs⟩ :=
      fun s hs e => start_step _ _ _ (sec _ _ (show (1 : Fin 6) ≠ 3 by decide)) (Subtype.ext (Prod.ext rfl e))
    cases hw : w (n - 1)
    · have hm : ∀ s : Fin 6, s.val < 4 ∨ w (n - 1) ≠ .S := fun s => Or.inr (by rw [hw]; simp)
      refine (e1 4 (hm 4) (by rw [hw]; rfl)).trans ?_
      exact start_step _ _ _ (sec _ _ (show (5 : Fin 6) ≠ 4 by decide))
        (Subtype.ext (Prod.ext rfl (show (w (n - 1)).next 5 = 2 by rw [hw]; rfl)))
    · exact e1 2 h' (by rw [hw]; rfl)
    · exact e1 2 h' (by rw [hw]; rfl)
  have G0 : ∀ n v h, v = (n, false) → vg w i v = ⟨(n, 0), h⟩ := by rintro n v h rfl; rfl
  have G2 : ∀ n v h, v = (n + 1 + i, true) → vg w i v = ⟨(n, 2), h⟩ := by
    rintro n v h rfl
    refine Subtype.ext (Prod.ext ?_ rfl)
    show n + 1 + i - 1 - i = n
    ring
  have s1 : ∀ t n, sv i n t 1 = (n + 1, false) := by intro t n; cases t <;> rfl
  have s3 : ∀ t n, sv i n t 3 = (n + i, true) := by intro t n; cases t <;> rfl
  have s0 : ∀ t n, sv i n t 0 = (n, false) := by intro t n; cases t <;> rfl
  have s2 : ∀ t n, sv i n t 2 = (n + 1 + i, true) := by intro t n; cases t <;> rfl
  have h4 : ∀ n : ZMod k, ∀ s : Fin 6, s.val < 4 → s.val < 4 ∨ w n ≠ .S := fun n s h => Or.inl h
  obtain ⟨⟨n, s⟩, h⟩ := a
  fin_cases s
  · exact (congrArg (strip w i).start (G0 n _ h (s0 (w n) n))).symm
  · exact (V1 n _ (Or.inl (by simp))).trans (congrArg (strip w i).start (G0 (n + 1) _ _ (s1 (w n) n))).symm
  · exact (congrArg (strip w i).start (G2 n _ h (s2 (w n) n))).symm
  · exact (V3 n _ (Or.inl (by simp))).trans (congrArg (strip w i).start
      (G2 (n - 1) _ _ ((s3 (w n) n).trans (by rw [sub_add_cancel])))).symm
  · cases hw : w n
    · refine Eq.trans ?_ (congrArg (strip w i).start
        (G2 n _ (Or.inl (by simp)) (show sv i n (w n) 4 = _ by rw [hw]; rfl))).symm
      exact start_step _ _ _ (sec _ _ (show (5 : Fin 6) ≠ 4 by decide))
        (Subtype.ext (Prod.ext rfl (show (w n).next 5 = 2 by rw [hw]; rfl)))
    · refine Eq.trans ?_ (congrArg (strip w i).start
        (G2 (n - 1) _ (Or.inl (by simp)) (show sv i n (w n) 4 = _ by rw [hw, sub_add_cancel]; rfl))).symm
      refine Eq.trans ?_ (V3 n (Or.inl (by simp)) _)
      exact start_step _ _ _ (sec _ _ (show (5 : Fin 6) ≠ 4 by decide))
        (Subtype.ext (Prod.ext rfl (show (w n).next 5 = 3 by rw [hw]; rfl)))
    · exact absurd hw (h.resolve_left (by simp))
  · cases hw : w n
    · refine Eq.trans ?_ (congrArg (strip w i).start
        (G0 n _ (Or.inl (by simp)) (show sv i n (w n) 5 = _ by rw [hw]; rfl))).symm
      exact start_step _ _ _ (sec _ _ (show (4 : Fin 6) ≠ 5 by decide))
        (Subtype.ext (Prod.ext rfl (show (w n).next 4 = 0 by rw [hw]; rfl)))
    · refine Eq.trans ?_ (congrArg (strip w i).start
        (G0 (n + 1) _ (Or.inl (by simp)) (show sv i n (w n) 5 = _ by rw [hw]; rfl))).symm
      refine Eq.trans ?_ (V1 n (Or.inl (by simp)) _)
      exact start_step _ _ _ (sec _ _ (show (4 : Fin 6) ≠ 5 by decide))
        (Subtype.ext (Prod.ext rfl (show (w n).next 4 = 1 by rw [hw]; rfl)))
    · exact absurd hw (h.resolve_left (by simp))

/-- does the side belong to the second triangle of a filled square -/
def up : Filling → Fin 6 → Bool
  | .R => ![false, false, true, true, false, true]
  | .L => ![false, true, true, false, true, false]
  | .S => fun _ => false

theorem up_ne {t : Filling} {s : Fin 6} (h : up t s = true) : t ≠ .S := by
  rintro rfl; exact absurd h (by simp [up])

theorem up_next (t : Filling) (s : Fin 6) : up t (t.next s) = up t s := by
  cases t <;> revert s <;> decide

theorem up_reach (t : Filling) (s : Fin 6) (h : s.val < 4 ∨ t ≠ .S) :
    ∃ m : ℕ, (t.next)^[m] s = if up t s then 2 else 0 := by
  have kR : ∀ s : Fin 6, ∃ m < 4, (Filling.next .R)^[m] s = if up .R s then 2 else 0 := by decide
  have kL : ∀ s : Fin 6, ∃ m < 4, (Filling.next .L)^[m] s = if up .L s then 2 else 0 := by decide
  have kS : ∀ s : Fin 6, s.val < 4 → ∃ m < 4, (Filling.next .S)^[m] s = if up .S s then 2 else 0 := by decide
  cases t
  · obtain ⟨m, -, hm⟩ := kR s; exact ⟨m, hm⟩
  · obtain ⟨m, -, hm⟩ := kL s; exact ⟨m, hm⟩
  · obtain ⟨m, -, hm⟩ := kS s (h.resolve_right (by simp)); exact ⟨m, hm⟩

/-- the polygon of a side of a strip -/
def ff {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (a : (strip w i).D) :
    ZMod k ⊕ {n // w n ≠ .S} :=
  if h : up (w a.1.1) a.1.2 = true then Sum.inr ⟨a.1.1, up_ne h⟩ else Sum.inl a.1.1

def fg {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) : ZMod k ⊕ {n // w n ≠ .S} → (strip w i).D
  | Sum.inl n => ⟨(n, 0), Or.inl (by simp)⟩
  | Sum.inr n => ⟨(n.1, 2), Or.inl (by simp)⟩

theorem ff_next {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (a : (strip w i).D) :
    ff w i ((strip w i).next a) = ff w i a := by
  have h : up (w a.1.1) ((w a.1.1).next a.1.2) = up (w a.1.1) a.1.2 := up_next _ _
  unfold ff
  by_cases h' : up (w a.1.1) a.1.2 = true
  · rw [dif_pos h']; exact dif_pos (h.trans h')
  · rw [dif_neg h']; exact dif_neg (fun h2 => h' (h.symm.trans h2))

theorem ff_fg {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (x : ZMod k ⊕ {n // w n ≠ .S}) :
    ff w i (fg w i x) = x := by
  have u0 : ∀ t, up t 0 = false := by intro t; cases t <;> rfl
  have u2 : ∀ t, t ≠ .S → up t 2 = true := by intro t h; cases t <;> first | rfl | exact absurd rfl h
  rcases x with n | ⟨n, hn⟩
  · exact dif_neg (fun h => by have := (u0 (w n)).symm.trans h; simp at this)
  · exact dif_pos (u2 (w n) hn)

theorem quot_iter {D : Type} (N : D → D) (r : D → D → Prop) (h : ∀ a, r a (N a)) (m : ℕ) (a : D) :
    Quot.mk r a = Quot.mk r (N^[m] a) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => exact (Quot.sound (h a)).trans (ih (N a))

theorem ff_quot {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k)
    (r : (strip w i).D → (strip w i).D → Prop) (hr : ∀ a, r a ((strip w i).next a)) (a : (strip w i).D) :
    Quot.mk r a = Quot.mk r (fg w i (ff w i a)) := by
  obtain ⟨m, hm⟩ := up_reach (w a.1.1) a.1.2 a.2
  rw [quot_iter _ r hr m a]
  congr 1
  apply Subtype.ext
  rw [strip_iter, hm]
  unfold ff
  by_cases h : up (w a.1.1) a.1.2 = true
  · rw [dif_pos h, if_pos h]; rfl
  · rw [dif_neg h, if_neg h]; rfl

/-- the edge of a side of a strip -/
def ef {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (a : (strip w i).D) :
    (ZMod k × Fin 3) ⊕ {n // w n ≠ .S} :=
  if h : a.1.2.val < 4 then Sum.inl (![a.1.1, a.1.1 + 1, a.1.1, a.1.1, 0, 0] a.1.2, ![0, 1, 2, 1, 0, 0] a.1.2)
    else Sum.inr ⟨a.1.1, a.2.resolve_left h⟩

def eg {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) : (ZMod k × Fin 3) ⊕ {n // w n ≠ .S} → (strip w i).D
  | Sum.inl n => ⟨(n.1, ![0, 3, 2] n.2), Or.inl (by obtain ⟨n, s⟩ := n; fin_cases s <;> simp)⟩
  | Sum.inr n => ⟨(n.1, 4), Or.inr n.2⟩

theorem ef_glue {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (a : (strip w i).D) :
    ef w i ((strip w i).glue a) = ef w i a := by
  obtain ⟨⟨n, s⟩, h⟩ := a
  fin_cases s <;> simp [ef, strip]

theorem ef_eg {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (x : (ZMod k × Fin 3) ⊕ {n // w n ≠ .S}) :
    ef w i (eg w i x) = x := by
  rcases x with ⟨n, s⟩ | ⟨n, hn⟩
  · fin_cases s <;> simp [ef, eg]
  · simp [ef, eg]

theorem ef_quot {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) (a : (strip w i).D) :
    a = eg w i (ef w i a) ∨ (strip w i).glue a = eg w i (ef w i a) := by
  obtain ⟨⟨n, s⟩, h⟩ := a
  fin_cases s
  · left; apply Subtype.ext; simp [ef, eg]
  · right; apply Subtype.ext; simp [ef, eg, strip]
  · left; apply Subtype.ext; simp [ef, eg]
  · left; apply Subtype.ext; simp [ef, eg]
  · left; apply Subtype.ext; simp [ef, eg]
  · right; apply Subtype.ext; simp [ef, eg, strip]

/-- connectivity of a strip, for any relation containing `next` and `glue` -/
theorem strip_conn {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k)
    (r : (strip w i).D → (strip w i).D → Prop) (hr : ∀ a, r a ((strip w i).next a))
    (hg : ∀ a, r a ((strip w i).glue a)) (a b : (strip w i).D) : Quot.mk r a = Quot.mk r b := by
  have B : ∀ n : ZMod k, ∀ s, ∀ h, Quot.mk r (⟨(n, s), h⟩ : (strip w i).D) =
      Quot.mk r (⟨(n, 0), Or.inl (by simp)⟩ : (strip w i).D) := by
    intro n s h
    have e1 := ff_quot w i r hr ⟨(n, s), h⟩
    by_cases hu : up (w n) s = true
    · have e2 : fg w i (ff w i ⟨(n, s), h⟩) = ⟨(n, 2), Or.inl (by simp)⟩ := by
        have : ff w i ⟨(n, s), h⟩ = Sum.inr ⟨n, up_ne hu⟩ := dif_pos hu
        rw [this]; rfl
      rw [e1, e2]
      have hS := up_ne hu
      have hm : ∀ s : Fin 6, s.val < 4 ∨ w n ≠ .S := fun s => Or.inr hS
      have f1 : ∀ s, up (w n) s = false → Quot.mk r (⟨(n, s), hm s⟩ : (strip w i).D) =
          Quot.mk r (⟨(n, 0), Or.inl (by simp)⟩ : (strip w i).D) := by
        intro s hs
        have e1 := ff_quot w i r hr ⟨(n, s), hm s⟩
        have : ff w i ⟨(n, s), hm s⟩ = Sum.inl n := dif_neg (fun h => by
          have := hs.symm.trans h; simp at this)
        rw [this] at e1; exact e1
      have f2 : ∀ s, up (w n) s = true → Quot.mk r (⟨(n, s), hm s⟩ : (strip w i).D) =
          Quot.mk r (⟨(n, 2), Or.inl (by simp)⟩ : (strip w i).D) := by
        intro s hs
        have e1 := ff_quot w i r hr ⟨(n, s), hm s⟩
        have : ff w i ⟨(n, s), hm s⟩ = Sum.inr ⟨n, hS⟩ := dif_pos hs
        rw [this] at e1; exact e1
      have g1 : Quot.mk r (⟨(n, 5), hm 5⟩ : (strip w i).D) = Quot.mk r (⟨(n, 4), hm 4⟩ : (strip w i).D) :=
        Quot.sound (hg ⟨(n, 5), hm 5⟩)
      have RL : ∀ t : Filling, t ≠ .S → t = .R ∨ t = .L := by
        intro t ht; cases t
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl ht
      rcases RL _ hS with hw | hw
      · exact (f2 5 (by rw [hw]; rfl)).symm.trans (g1.trans (f1 4 (by rw [hw]; rfl)))
      · exact (f2 4 (by rw [hw]; rfl)).symm.trans (g1.symm.trans (f1 5 (by rw [hw]; rfl)))
    · have e2 : fg w i (ff w i ⟨(n, s), h⟩) = ⟨(n, 0), Or.inl (by simp)⟩ := by
        have : ff w i ⟨(n, s), h⟩ = Sum.inl n := dif_neg hu
        rw [this]; rfl
      rw [e1, e2]
  have C : ∀ n : ZMod k, Quot.mk r (⟨(n, 0), Or.inl (by simp)⟩ : (strip w i).D) =
      Quot.mk r (⟨(n + 1, 0), Or.inl (by simp)⟩ : (strip w i).D) := by
    intro n
    have g1 : Quot.mk r (⟨(n, 1), Or.inl (by simp)⟩ : (strip w i).D) =
        Quot.mk r (⟨(n + 1, 3), Or.inl (by simp)⟩ : (strip w i).D) :=
      Quot.sound (hg ⟨(n, 1), Or.inl (by simp)⟩)
    exact (B n 1 _).symm.trans (g1.trans (B (n + 1) 3 _))
  have D : ∀ m : ℕ, Quot.mk r (⟨((m : ZMod k), 0), Or.inl (by simp)⟩ : (strip w i).D) =
      Quot.mk r (⟨(0, 0), Or.inl (by simp)⟩ : (strip w i).D) := by
    intro m
    induction m with
    | zero => congr 1; exact Subtype.ext (Prod.ext (by simp) rfl)
    | succ m ih =>
      rw [← ih, C (m : ZMod k)]
      congr 1; exact Subtype.ext (Prod.ext (by push_cast; rfl) rfl)
  have E : ∀ a : (strip w i).D, Quot.mk r a = Quot.mk r (⟨(0, 0), Or.inl (by simp)⟩ : (strip w i).D) := by
    rintro ⟨⟨n, s⟩, h⟩
    rw [B n s h, ← D n.val]
    congr 1; exact Subtype.ext (Prod.ext (ZMod.natCast_zmod_val n).symm rfl)
  rw [E a, E b]

theorem strip_cyl {k : ℕ} [NeZero k] (w : ZMod k → Filling) (i : ZMod k) : (strip w i).IsCylinder 0 := by
  have hV : Nat.card (strip w i).Vertex = 2 * k := by
    have h := card_quot (fun a b : (strip w i).D => (strip w i).glue a ≠ a ∧ b = (strip w i).next ((strip w i).glue a))
      (vf w i) (vg w i) (by rintro a b ⟨h, rfl⟩; exact vf_glue w i a h) (vf_vg w i) (start_vg w i)
    refine h.trans ?_
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
  have hF : Nat.card (strip w i).Face = k + Nat.card {n // w n ≠ .S} := by
    have h := card_quot (fun a b : (strip w i).D => b = (strip w i).next a)
      (ff w i) (fg w i) (by rintro a b rfl; exact (ff_next w i a).symm) (ff_fg w i)
      (ff_quot w i _ (fun a => rfl))
    refine h.trans ?_
    rw [Nat.card_sum, Nat.card_zmod]
  have hE : Nat.card (strip w i).Edge = k * 3 + Nat.card {n // w n ≠ .S} := by
    have h := card_quot (fun a b : (strip w i).D => b = (strip w i).glue a)
      (ef w i) (eg w i) (by rintro a b rfl; exact (ef_glue w i a).symm) (ef_eg w i)
      (by
        intro a
        rcases ef_quot w i a with h | h
        · rw [← h]
        · rw [← h]; exact Quot.sound rfl)
    refine h.trans ?_
    rw [Nat.card_sum, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin]
  have s0 : ∀ t (n : ZMod k), sv i n t 0 = (n, false) := by intro t n; cases t <;> rfl
  have s2 : ∀ t (n : ZMod k), sv i n t 2 = (n + 1 + i, true) := by intro t n; cases t <;> rfl
  have e0 : ∀ t (n : ZMod k), ev i n t 0 = (n + 1, false) := by intro t n; cases t <;> rfl
  have e2 : ∀ t (n : ZMod k), ev i n t 2 = (n + i, true) := by intro t n; cases t <;> rfl
  refine ⟨strip_poly w i, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    exact Quot.eqvGen_exact (strip_conn w i _ (fun a => Or.inl rfl) (fun a => Or.inr rfl) a b)
  · intro j
    rw [start_vg, start_vg w i ((strip w i).inn (j + 1))]
    congr 2
    exact (sv_next i j (w j) 0 (Or.inl (by simp))).trans ((e0 _ _).trans (s0 _ _).symm)
  · intro j
    rw [start_vg, start_vg w i ((strip w i).out j)]
    congr 2
    refine (sv_next i (j + 1 - i) (w (j + 1 - i)) 2 (Or.inl (by simp))).trans ((e2 _ _).trans (Eq.trans ?_ (s2 _ _).symm))
    show (j + 1 - i + i, true) = (j - i + 1 + i, true)
    congr 1; ring
  · rw [hV, add_zero]
  · rw [hV, hF, hE]; ring

theorem stack_cyl {k : ℕ} [NeZero k] (w w' : ZMod k → Filling) (i i' : ZMod k) :
    ((strip w i).stack (strip w' i')).IsCylinder k := by
  have hP := stack_poly (strip_poly w i) (strip_poly w' i')
  have s0 : ∀ i t (n : ZMod k), sv i n t 0 = (n, false) := by intro i t n; cases t <;> rfl
  have s2 : ∀ i t (n : ZMod k), sv i n t 2 = (n + 1 + i, true) := by intro i t n; cases t <;> rfl
  have e0 : ∀ i t (n : ZMod k), ev i n t 0 = (n + 1, false) := by intro i t n; cases t <;> rfl
  have e2 : ∀ i t (n : ZMod k), ev i n t 2 = (n + i, true) := by intro i t n; cases t <;> rfl
  have vn0 : ∀ w i (a : (strip (k := k) w i).D), a.1.2 = 0 → vf w i ((strip w i).next a) = (a.1.1 + 1, false) := by
    intro w i a h
    refine (sv_next i _ _ _ a.2).trans ?_
    rw [h]; exact e0 _ _ _
  have vn2 : ∀ w i (a : (strip (k := k) w i).D), a.1.2 = 2 → vf w i ((strip w i).next a) = (a.1.1 + i, true) := by
    intro w i a h
    refine (sv_next i _ _ _ a.2).trans ?_
    rw [h]; exact e2 _ _ _
  have v0 : ∀ w i (a : (strip (k := k) w i).D), a.1.2 = 0 → vf w i a = (a.1.1, false) := by
    intro w i a h
    show sv i _ _ a.1.2 = _
    rw [h]; exact s0 _ _ _
  have v2 : ∀ w i (a : (strip (k := k) w i).D), a.1.2 = 2 → vf w i a = (a.1.1 + 1 + i, true) := by
    intro w i a h
    show sv i _ _ a.1.2 = _
    rw [h]; exact s2 _ _ _
  have gl : ∀ a : (strip w i).D, a.1.2 ≠ 0 →
      ((strip w i).stack (strip w' i')).glue (Sum.inl a) = Sum.inl ((strip w i).glue a) := by
    intro a h; rw [stack_glue_inl, if_neg h]
  have gr : ∀ a : (strip w' i').D, a.1.2 ≠ 2 →
      ((strip w i).stack (strip w' i')).glue (Sum.inr a) = Sum.inr ((strip w' i').glue a) := by
    intro a h; rw [stack_glue_inr, if_neg h]
  have gl0 : ∀ a : (strip w i).D, a.1.2 = 0 →
      ((strip w i).stack (strip w' i')).glue (Sum.inl a) = Sum.inr ((strip w' i').out a.1.1) := by
    intro a h; rw [stack_glue_inl, if_pos h]
  have gr2 : ∀ a : (strip w' i').D, a.1.2 = 2 →
      ((strip w i).stack (strip w' i')).glue (Sum.inr a) = Sum.inl ((strip w i).inn (a.1.1 + i')) := by
    intro a h; rw [stack_glue_inr, if_pos h]
  have fix0 : ∀ w i (a : (strip (k := k) w i).D), a.1.2 = 0 → (strip w i).glue a = a := by
    intro w i a h
    obtain ⟨⟨n, s⟩, hs⟩ := a
    simp only at h; subst h; rfl
  have fix2 : ∀ w i (a : (strip (k := k) w i).D), a.1.2 = 2 → (strip w i).glue a = a := by
    intro w i a h
    obtain ⟨⟨n, s⟩, hs⟩ := a
    simp only at h; subst h; rfl
  -- vertices
  let f : (strip w i).D ⊕ (strip w' i').D → ZMod k × Fin 3 :=
    Sum.elim (fun a => ((vf w i a).1, if (vf w i a).2 then 2 else 1))
      (fun a => ((vf w' i' a).1, if (vf w' i' a).2 then 1 else 0))
  let g : ZMod k × Fin 3 → (strip w i).D ⊕ (strip w' i').D := fun v =>
    ![Sum.inr (vg w' i' (v.1, false)), Sum.inl (vg w i (v.1, false)), Sum.inl (vg w i (v.1, true))] v.2
  have SL : ∀ a b : (strip w i).D, (strip w i).start a = (strip w i).start b →
      ((strip w i).stack (strip w' i')).start (Sum.inl a) = ((strip w i).stack (strip w' i')).start (Sum.inl b) := by
    intro a b
    refine quot_map _ (fun a b => ((strip w i).stack (strip w' i')).glue a ≠ a ∧
      b = ((strip w i).stack (strip w' i')).next (((strip w i).stack (strip w' i')).glue a)) Sum.inl ?_
    rintro a b ⟨h, rfl⟩
    have h0 : a.1.2 ≠ 0 := fun h' => h (fix0 _ _ _ h')
    refine Quot.sound ⟨?_, ?_⟩
    · rw [gl a h0]; exact fun h' => h (Sum.inl_injective h')
    · rw [gl a h0]; rfl
  have SR : ∀ a b : (strip w' i').D, (strip w' i').start a = (strip w' i').start b →
      ((strip w i).stack (strip w' i')).start (Sum.inr a) = ((strip w i).stack (strip w' i')).start (Sum.inr b) := by
    intro a b
    refine quot_map _ (fun a b => ((strip w i).stack (strip w' i')).glue a ≠ a ∧
      b = ((strip w i).stack (strip w' i')).next (((strip w i).stack (strip w' i')).glue a)) Sum.inr ?_
    rintro a b ⟨h, rfl⟩
    have h0 : a.1.2 ≠ 2 := fun h' => h (fix2 _ _ _ h')
    refine Quot.sound ⟨?_, ?_⟩
    · rw [gr a h0]; exact fun h' => h (Sum.inr_injective h')
    · rw [gr a h0]; rfl
  have hf : ∀ a, ((strip w i).stack (strip w' i')).glue a ≠ a →
      f a = f (((strip w i).stack (strip w' i')).next (((strip w i).stack (strip w' i')).glue a)) := by
    rintro (a | a) h
    · by_cases h0 : a.1.2 = 0
      · rw [gl0 a h0]
        show ((vf w i a).1, if (vf w i a).2 then 2 else 1) =
          ((vf w' i' ((strip w' i').next ((strip w' i').out a.1.1))).1,
            if (vf w' i' ((strip w' i').next ((strip w' i').out a.1.1))).2 then 1 else 0)
        rw [v0 _ _ a h0, vn2 w' i' ((strip w' i').out a.1.1) rfl]
        show (a.1.1, (1 : Fin 3)) = (a.1.1 - i' + i', 1)
        rw [sub_add_cancel]
      · rw [gl a h0] at h ⊢
        have := vf_glue w i a (fun h' => h (congrArg _ h'))
        show ((vf w i a).1, if (vf w i a).2 then 2 else 1) =
          ((vf w i ((strip w i).next ((strip w i).glue a))).1,
            if (vf w i ((strip w i).next ((strip w i).glue a))).2 then 2 else 1)
        rw [← this]
    · by_cases h0 : a.1.2 = 2
      · rw [gr2 a h0]
        show ((vf w' i' a).1, if (vf w' i' a).2 then 1 else 0) =
          ((vf w i ((strip w i).next ((strip w i).inn (a.1.1 + i')))).1,
            if (vf w i ((strip w i).next ((strip w i).inn (a.1.1 + i')))).2 then 2 else 1)
        rw [v2 _ _ a h0, vn0 w i ((strip w i).inn (a.1.1 + i')) rfl]
        show (a.1.1 + 1 + i', (1 : Fin 3)) = (a.1.1 + i' + 1, 1)
        congr 1; ring
      · rw [gr a h0] at h ⊢
        have := vf_glue w' i' a (fun h' => h (congrArg _ h'))
        show ((vf w' i' a).1, if (vf w' i' a).2 then 1 else 0) =
          ((vf w' i' ((strip w' i').next ((strip w' i').glue a))).1,
            if (vf w' i' ((strip w' i').next ((strip w' i').glue a))).2 then 1 else 0)
        rw [← this]
  have hfg : ∀ v, f (g v) = v := by
    rintro ⟨v, s⟩
    fin_cases s
    · show ((vf w' i' (vg w' i' (v, false))).1, if (vf w' i' (vg w' i' (v, false))).2 then (1 : Fin 3) else 0) = _
      rw [vf_vg]; rfl
    · show ((vf w i (vg w i (v, false))).1, if (vf w i (vg w i (v, false))).2 then (2 : Fin 3) else 1) = _
      rw [vf_vg]; rfl
    · show ((vf w i (vg w i (v, true))).1, if (vf w i (vg w i (v, true))).2 then (2 : Fin 3) else 1) = _
      rw [vf_vg]; rfl
  have mid : ∀ v : ZMod k, ((strip w i).stack (strip w' i')).start (Sum.inr (vg w' i' (v, true))) =
      ((strip w i).stack (strip w' i')).start (Sum.inl (vg w i (v, false))) := by
    intro v
    have h1 := gr2 (vg w' i' (v, true)) rfl
    have h2 : ((strip w i).stack (strip w' i')).start (Sum.inr (vg w' i' (v, true))) =
        ((strip w i).stack (strip w' i')).start (Sum.inl ((strip w i).next ((strip w i).inn ((vg w' i' (v, true)).1.1 + i')))) := by
      refine start_step _ _ _ ?_ ?_
      · rw [h1]; exact Sum.inl_ne_inr
      · rw [h1]; rfl
    refine h2.trans (SL _ _ ?_)
    rw [start_vg]
    congr 2
    rw [vn0 w i _ rfl]
    show (v - 1 - i' + i' + 1, false) = (v, false)
    congr 1; ring
  have hgf : ∀ a, ((strip w i).stack (strip w' i')).start a = ((strip w i).stack (strip w' i')).start (g (f a)) := by
    rintro (a | a)
    · refine (SL _ _ (start_vg w i a)).trans ?_
      obtain ⟨v, b, hv⟩ : ∃ v b, vf w i a = (v, b) := ⟨_, _, rfl⟩
      show _ = ((strip w i).stack (strip w' i')).start (g ((vf w i a).1, if (vf w i a).2 then 2 else 1))
      rw [hv]; cases b <;> rfl
    · refine (SR _ _ (start_vg w' i' a)).trans ?_
      obtain ⟨v, b, hv⟩ : ∃ v b, vf w' i' a = (v, b) := ⟨_, _, rfl⟩
      show _ = ((strip w i).stack (strip w' i')).start (g ((vf w' i' a).1, if (vf w' i' a).2 then 1 else 0))
      rw [hv]; cases b
      · rfl
      · exact mid v
  have hV : Nat.card ((strip w i).stack (strip w' i')).Vertex = k * 3 := by
    have h := card_quot _ f g (by rintro a b ⟨h, rfl⟩; exact hf a h) hfg hgf
    refine h.trans ?_
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hF : Nat.card ((strip w i).stack (strip w' i')).Face =
      (k + Nat.card {n // w n ≠ .S}) + (k + Nat.card {n // w' n ≠ .S}) := by
    have h := card_quot (fun a b : ((strip w i).stack (strip w' i')).D => b = ((strip w i).stack (strip w' i')).next a)
      (Sum.map (ff w i) (ff w' i')) (Sum.map (fg w i) (fg w' i'))
      (by
        rintro (a | a) b rfl
        · exact (congrArg Sum.inl (ff_next w i a)).symm
        · exact (congrArg Sum.inr (ff_next w' i' a)).symm)
      (by
        rintro (x | x)
        · exact congrArg Sum.inl (ff_fg w i x)
        · exact congrArg Sum.inr (ff_fg w' i' x))
      (by
        rintro (a | a)
        · exact quot_map (fun a b => b = (strip w i).next a) _ Sum.inl
            (by rintro a b rfl; exact Quot.sound rfl) (ff_quot w i (fun a b => b = (strip w i).next a) (fun a => rfl) a)
        · exact quot_map (fun a b => b = (strip w' i').next a) _ Sum.inr
            (by rintro a b rfl; exact Quot.sound rfl) (ff_quot w' i' (fun a b => b = (strip w' i').next a) (fun a => rfl) a))
    refine h.trans ?_
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_zmod]
  have hE : Nat.card ((strip w i).stack (strip w' i')).Edge =
      (k * 2 + Nat.card {n // w n ≠ .S}) + (k * 3 + Nat.card {n // w' n ≠ .S}) := by
    let f : (strip w i).D ⊕ (strip w' i').D →
        ((ZMod k × Bool) ⊕ {n // w n ≠ .S}) ⊕ ((ZMod k × Fin 3) ⊕ {n // w' n ≠ .S}) :=
      Sum.elim (fun a => match ef w i a with
        | Sum.inl (n, 0) => Sum.inr (Sum.inl (n - i', 2))
        | Sum.inl (n, 1) => Sum.inl (Sum.inl (n, false))
        | Sum.inl (n, 2) => Sum.inl (Sum.inl (n, true))
        | Sum.inr x => Sum.inl (Sum.inr x)) (fun a => Sum.inr (ef w' i' a))
    let g : ((ZMod k × Bool) ⊕ {n // w n ≠ .S}) ⊕ ((ZMod k × Fin 3) ⊕ {n // w' n ≠ .S}) →
        (strip w i).D ⊕ (strip w' i').D :=
      Sum.map (fun x => eg w i (Sum.map (fun n => (n.1, if n.2 then 2 else 1)) id x)) (eg w' i')
    have h := card_quot (fun a b : ((strip w i).stack (strip w' i')).D => b = ((strip w i).stack (strip w' i')).glue a)
      f g
      (by
        rintro (a | a) b rfl
        · by_cases h0 : a.1.2 = 0
          · rw [gl0 a h0]
            have e0 : f (Sum.inl a) = Sum.inr (Sum.inl (a.1.1 - i', 2)) := by
              have e1 : ef w i a = Sum.inl (a.1.1, 0) := by
                obtain ⟨⟨n, s⟩, hs⟩ := a
                simp only at h0; subst h0; simp [ef]
              simp only [f, Sum.elim_inl, e1]
            have e2 : ef w' i' ((strip w' i').out a.1.1) = Sum.inl (a.1.1 - i', 2) := by simp [ef, strip]
            exact e0.trans (congrArg Sum.inr e2).symm
          · rw [gl a h0]
            show f (Sum.inl a) = f (Sum.inl ((strip w i).glue a))
            simp only [f, Sum.elim_inl, ef_glue w i a]
        · by_cases h0 : a.1.2 = 2
          · rw [gr2 a h0]
            obtain ⟨⟨n, s⟩, hs⟩ := a
            simp only at h0; subst h0
            have e1 : ef w' i' ⟨(n, 2), hs⟩ = Sum.inl (n, 2) := by simp [ef]
            have e2 : ef w i ((strip w i).inn (n + i')) = Sum.inl (n + i', 0) := by simp [ef, strip]
            show Sum.inr (ef w' i' ⟨(n, 2), hs⟩) = f (Sum.inl ((strip w i).inn (n + i')))
            rw [e1]
            simp only [f, Sum.elim_inl, e2, add_sub_cancel_right]
          · rw [gr a h0]
            exact (congrArg Sum.inr (ef_glue w' i' a)).symm)
      (by
        rintro ((⟨n, b⟩ | x) | x)
        · show f (Sum.inl (eg w i (Sum.inl (n, if b then 2 else 1)))) = _
          simp only [f, Sum.elim_inl, ef_eg]
          cases b <;> rfl
        · show f (Sum.inl (eg w i (Sum.inr x))) = _
          simp only [f, Sum.elim_inl, ef_eg]
        · exact congrArg Sum.inr (ef_eg w' i' x))
      (by
        have QL : ∀ a b : (strip w i).D, (a = b ∨ (strip w i).glue a = b) → a.1.2 ≠ 0 →
            Quot.mk (fun a b : ((strip w i).stack (strip w' i')).D => b = ((strip w i).stack (strip w' i')).glue a)
              (Sum.inl a) = Quot.mk _ (Sum.inl b) := by
          rintro a b (rfl | rfl) h0
          · rfl
          · exact Quot.sound (gl a h0).symm
        have QR : ∀ a b : (strip w' i').D, (a = b ∨ (strip w' i').glue a = b) →
            Quot.mk (fun a b : ((strip w i).stack (strip w' i')).D => b = ((strip w i).stack (strip w' i')).glue a)
              (Sum.inr a) = Quot.mk _ (Sum.inr b) := by
          rintro a b h
          by_cases h0 : a.1.2 = 2
          · rcases h with h | h
            · rw [h]; rfl
            · rw [← h, fix2 _ _ _ h0]; rfl
          · rcases h with rfl | rfl
            · rfl
            · exact Quot.sound (gr a h0).symm
        rintro (a | a)
        · by_cases h0 : a.1.2 = 0
          · have e0 : f (Sum.inl a) = Sum.inr (Sum.inl (a.1.1 - i', 2)) := by
              have e1 : ef w i a = Sum.inl (a.1.1, 0) := by
                obtain ⟨⟨n, s⟩, hs⟩ := a
                simp only at h0; subst h0; simp [ef]
              simp only [f, Sum.elim_inl, e1]
            rw [e0]
            refine Quot.sound ?_
            rw [gl0 a h0]; rfl
          · have h1 := ef_quot w i a
            have h2 : g (f (Sum.inl a)) = Sum.inl (eg w i (ef w i a)) := by
              have h3 : ∀ n, ef w i a ≠ Sum.inl (n, 0) := by
                intro n hn
                obtain ⟨⟨m, s⟩, hs⟩ := a
                fin_cases s <;> simp [ef] at hn h0
              simp only [f, Sum.elim_inl]
              generalize ef w i a = x at h3
              rcases x with ⟨n, s⟩ | x
              · fin_cases s
                · exact absurd rfl (h3 n)
                · rfl
                · rfl
              · rfl
            rw [h2]
            exact QL _ _ h1 h0
        · exact QR _ _ (ef_quot w' i' a))
    refine h.trans ?_
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_zmod,
      Nat.card_eq_fintype_card (α := Fin 3), Fintype.card_fin, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  refine ⟨hP, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    refine Quot.eqvGen_exact ?_
    have QL : ∀ a b : (strip w i).D, Quot.mk (fun x y : ((strip w i).stack (strip w' i')).D =>
        y = ((strip w i).stack (strip w' i')).next x ∨ y = ((strip w i).stack (strip w' i')).glue x) (Sum.inl a) =
        Quot.mk _ (Sum.inl b) := by
      intro a b
      refine quot_map (fun x y => y = (strip w i).next x ∨ y = (strip w i).glue x) _ Sum.inl ?_
        (strip_conn w i _ (fun a => Or.inl rfl) (fun a => Or.inr rfl) a b)
      rintro a b (rfl | rfl)
      · exact Quot.sound (Or.inl rfl)
      · by_cases h0 : a.1.2 = 0
        · rw [fix0 _ _ _ h0]
        · exact Quot.sound (Or.inr (gl a h0).symm)
    have QR : ∀ a b : (strip w' i').D, Quot.mk (fun x y : ((strip w i).stack (strip w' i')).D =>
        y = ((strip w i).stack (strip w' i')).next x ∨ y = ((strip w i).stack (strip w' i')).glue x) (Sum.inr a) =
        Quot.mk _ (Sum.inr b) := by
      intro a b
      refine quot_map (fun x y => y = (strip w' i').next x ∨ y = (strip w' i').glue x) _ Sum.inr ?_
        (strip_conn w' i' _ (fun a => Or.inl rfl) (fun a => Or.inr rfl) a b)
      rintro a b (rfl | rfl)
      · exact Quot.sound (Or.inl rfl)
      · by_cases h0 : a.1.2 = 2
        · rw [fix2 _ _ _ h0]
        · exact Quot.sound (Or.inr (gr a h0).symm)
    have M : Quot.mk (fun x y : ((strip w i).stack (strip w' i')).D =>
        y = ((strip w i).stack (strip w' i')).next x ∨ y = ((strip w i).stack (strip w' i')).glue x)
          (Sum.inl ((strip w i).inn 0)) = Quot.mk _ (Sum.inr ((strip w' i').out 0)) :=
      Quot.sound (Or.inr (gl0 ((strip w i).inn 0) rfl).symm)
    rcases a with a | a <;> rcases b with b | b
    · exact QL a b
    · exact (QL a _).trans (M.trans (QR _ b))
    · exact ((QL b _).trans (M.trans (QR _ a))).symm
    · exact QR a b
  · intro j; exact SR _ _ ((strip_cyl w' i').2.2.1 j)
  · intro j; exact SL _ _ ((strip_cyl w i).2.2.2.1 j)
  · rw [hV]; ring
  · rw [hV, hF, hE]; ring

theorem all_good : ∀ (k : ℕ) [NeZero k],
    (∀ q ∈ (bvCycle k).support, q ∈ flipCells k 0) ∧
    boundary k (bvCycle k) = 0 ∧
    ¬ NullHomologous 0 (bvCycle k) ∧
    (Even k → NullHomologous k (stack (bvCycle k) (bvCycle k))) := by
  intro k _
  have mem_iff : ∀ m (c : Chain k), c ∈ Finsupp.supported (ZMod 2) (ZMod 2) (flipCells k m) ↔
      ∀ q ∈ c.support, q ∈ flipCells k m := by
    intro m c; rw [Finsupp.mem_supported]; rfl
  refine ⟨?_, bd_cycle k, ?_, ?_⟩
  · rw [← mem_iff]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Finsupp.single_mem_supported _ _ ⟨_, strip_cyl _ _, rfl⟩
  · rintro ⟨b, hb, h⟩
    have h1 := cocycle_good b ((good_iff b).2 (fun q hq => by
      obtain ⟨α, hα, e⟩ := hb q hq
      exact ⟨α, hα.1, e⟩))
    rw [h, sts_cycle] at h1
    exact absurd h1 (by decide)
  · rintro ⟨p, hp⟩
    refine ⟨cB k p, ?_, bd_cB k p hp⟩
    rw [← mem_iff]
    refine Submodule.sum_mem _ fun l _ => ?_
    rw [cD, map_sum, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [bvCycle_eq, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [cA, map_sum]
    refine Submodule.sum_mem _ fun j' _ => ?_
    rw [stackL_apply, st, st, stack_mk]
    exact Finsupp.single_mem_supported _ _ ⟨_, stack_cyl _ _ _ _, rfl⟩


end C2FlipProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_04468_c2.main := by
  intro k _
  exact C2FlipProof.all_good k
