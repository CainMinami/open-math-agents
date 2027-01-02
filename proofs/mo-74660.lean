import OMAStatements.S_mo_74660
import Mathlib

/-! New: one lemma `F` gives all matrix dimensions. If the entries outside a set `P` of positions are a function of the entries in `P`, the dimension is
the size of `P`, counted by `decide`. The symplectic condition is read entry by entry as `A i j = ± A (j + 8) (i + 8)`. The invariant subspaces are found
by moving coordinate vectors with matrices that have two entries, and the case of `sl` follows from that of `so`. -/

open OMA.S_mo_74660 Matrix Module Finset
open OMA.S_mo_74660 renaming rayStab → ρ, contactH14 → Λ, IsInvSub → I, quotAction → κ, octMul → μ, octConj → χ, heisBracket → β, quatMul → μ₄, quatConj → χ₄, sp16R → σ

theorem F {n} {S : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (P : Fin n × Fin n → Prop) [DecidablePred P] (ψ : Matrix (Fin n) (Fin n) ℝ → Fin n → Fin n → ℝ) (c : ∀ A, A ∈ S ↔ ∀ i j, ¬P (i, j) → A i j = ψ A i j) (a : ∀ A B, (∀ i j, P (i, j) → A i j = B i j) → ∀ i j, ¬P (i, j) → ψ A i j = ψ B i j := by grind) : finrank ℝ S = Fintype.card {p // P p} := by
  let r : S →ₗ[ℝ] {p // P p} → ℝ := ⟨⟨fun A p ↦ A.1 p.1.1 p.1.2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  rw [(LinearEquiv.ofBijective r ⟨fun A B h ↦ ?_, fun f ↦ ?_⟩).finrank_eq, finrank_fintype_fun_eq_card]
  · have l i j k : A.1 i j = B.1 i j := congrFun h ⟨(i, j), k⟩
    ext i j
    have := (c _).1 A.2 i j
    have := (c _).1 B.2 i j
    grind
  · let B : Matrix (Fin n) (Fin n) ℝ := of fun i j ↦ if h : P (i, j) then f ⟨_, h⟩ else 0
    let C : Matrix (Fin n) (Fin n) ℝ := of fun i j ↦ if P (i, j) then B i j else ψ B i j
    exact ⟨⟨C, (c _).2 fun i j k ↦ (if_neg k).trans (a _ _ (fun i j k ↦ (if_pos k).symm) _ _ k)⟩, funext fun ⟨p, h⟩ ↦ (if_pos h).trans (dif_pos h)⟩

theorem so n : finrank ℝ (soR n) = Fintype.card {p : Fin n × Fin n // p.1 < p.2} := by
  refine F (fun p ↦ p.1 < p.2) (fun A i j ↦ if j < i then -A j i else 0) fun A ↦ ?_
  change Aᵀ = -A ↔ _
  simp [← Matrix.ext_iff]
  grind

theorem so' : finrank ℝ (ρ (soR 16)) = 105 := by
  refine (F (fun p ↦ p.1 < p.2 ∧ p.1 ≠ 0) (fun A i j ↦ if j < i ∧ j ≠ 0 then -A j i else 0) fun A ↦ ?_).trans (by decide +kernel)
  change (Aᵀ = -A ∧ _) ↔ _
  simp [← Matrix.ext_iff]
  grind

theorem E {V n} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (f : Dual ℝ V) x (h : f x ≠ 0) (i : finrank ℝ V = n + 1) : finrank ℝ (LinearMap.ker f) = n := by
  have := f.finrank_ker_add_one_of_ne_zero fun j ↦ h (by simp [j])
  omega

theorem sl' : finrank ℝ (ρ (slR 16)) = 240 := by
  refine (F (fun p ↦ p.2 ≠ 0) (fun A i _ ↦ if i = 0 then -∑ k : Fin 15, A k.succ k.succ else 0) (fun A ↦ ?_) fun A B h ↦ by simp [h]).trans (by decide +kernel)
  change (A.trace = 0 ∧ _) ↔ _
  simp [trace, Fin.sum_univ_succ (n := 15)]
  grind

def s (i j : Fin 16) : ℝ := if i < 8 ↔ j < 8 then -1 else 1

theorem K (i j : Fin 16) : sympJ16 i j = if j = i + 8 then if i < 8 then 1 else -1 else 0 := by
  simp [sympJ16, Fin.ext_iff, Fin.val_add, Fin.lt_def]
  grind

theorem D : ∀ i : Fin 16, i + 8 + 8 = i := by decide

theorem D' : ∀ i : Fin 16, (i + 8 = 0 ↔ i = 8) ∧ (i + 8 = 8 ↔ i = 0) ∧ (i + 8 < 8 ↔ ¬i < 8) := by decide

theorem R {A} : A ∈ σ ↔ ∀ i j, A i j = s i j * A (j + 8) (i + 8) := by
  have k (i j : Fin 16) : i = j + 8 ↔ j = i + 8 := by decide +revert
  change _ = 0 ↔ _
  simp [← Matrix.ext_iff, mul_apply, K, k, s]
  constructor <;> intro h i j <;> have := h (i + 8) j <;> grind [D]

theorem S (i j) : s (j + 8) (i + 8) = s i j ∧ s i j * s i j = 1 ∧ s i (i + 8) = 1 := by
  grind [s]

theorem sp : finrank ℝ σ = 136 := by
  refine (F (fun p ↦ p.1 ≤ p.2 + 8) (fun A i j ↦ s i j * A (j + 8) (i + 8)) fun A ↦ R.trans ⟨fun h i j _ ↦ h i j, fun h i j ↦ ?_⟩).trans (by decide +kernel)
  grind [D, S, h i j, h (j + 8) (i + 8)]

theorem sp' : finrank ℝ (ρ σ) = 121 := by
  refine (F (fun p ↦ p.1 ≤ p.2 + 8 ∧ (p.2 = 0 → p.1 = 0) ∧ (p.1 = 8 → p.2 = 8)) (fun A i j ↦ if (j = 0 ∧ i ≠ 0) ∨ (i = 8 ∧ j ≠ 8) then 0 else s i j * A (j + 8) (i + 8)) fun A ↦ ⟨fun h i j _ ↦ ?_, fun h ↦ And.intro (R.2 fun i j ↦ ?_) fun i k ↦ ?_⟩).trans (by decide +kernel)
  · grind [D', R.1 h.1 i j, h.2 (j + 8), h.2 i]
  · grind [D, D', S i j, h i j, h (j + 8) (i + 8)]
  · grind [h i 0]

def u (v : Fin 15 → ℝ) : Fin 16 → ℝ := Fin.cons 0 v

def T (p : Fin 16) : Fin 15 → ℝ := fun i ↦ if i.succ = p then 1 else 0

theorem uT p r : u (T p) r = if r = p ∧ r ≠ 0 then 1 else 0 := by
  cases r using Fin.cases <;> simp [u, T]

theorem uL a b x y p : u (a • x + b • y) p = a * u x p + b * u y p := by
  cases p using Fin.cases <;> simp [u]

theorem q p r p' r' (x y : ℝ) v : κ (single p r x + single p' r' y) v = (x * u v r) • T p + (y * u v r') • T p' := by
  have h (r : Fin 16) : ∑ j : Fin 15, (if r = j.succ then v j else 0) = u v r := by
    cases r using Fin.cases <;> simp [u, Fin.succ_ne_zero, eq_comm]
  ext i
  simp [κ, single_apply, add_mul, sum_add_distrib, T, ← h, ite_and, eq_comm, mul_sum]
  done

variable {W : Submodule ℝ (Fin 15 → ℝ)}

theorem Y {x} (h : ∀ p ≠ 0, u x p ≠ 0 → T p ∈ W) : x ∈ W := by
  rw [show x = ∑ i, x i • T i.succ by ext; simp [T]]
  exact W.sum_mem fun i _ ↦ by
    by_cases j : x i = 0
    · simp [j]
    · exact W.smul_mem _ (h _ i.succ_ne_zero j)

theorem N (h : W ≠ ⊥) : ∃ v ∈ W, ∃ p ≠ 0, u v p ≠ 0 := by
  have ⟨v, l, m⟩ := W.ne_bot_iff.1 h
  have ⟨j, m⟩ := Function.ne_iff.1 m
  exact ⟨v, l, _, j.succ_ne_zero, m⟩

theorem so_irr (h : I (ρ (soR 16)) W) : W = ⊥ ∨ W = ⊤ := by
  have g p r {v} (i : v ∈ W) (j : p ≠ 0) (k : r ≠ 0) : u v r • T p + (-u v p) • T r ∈ W := by
    have := h (single p r 1 + single r p (-1)) ⟨by change _ᵀ = -_; simp [← single_neg, add_comm], by simp [single_apply, j, k]⟩ v i
    simpa only [q, one_mul, neg_one_mul] using this
  refine or_iff_not_imp_left.2 fun k ↦ eq_top_iff.2 fun x _ ↦ ?_
  have ⟨v, l, j, k, m⟩ := N k
  have t c (n : c ≠ j) (o : c ≠ 0) : T c ∈ W := by
    have ⟨a, p⟩ := (by decide : ∀ c d : Fin 16, ∃ a, a ≠ 0 ∧ a ≠ c ∧ a ≠ d) c j
    have := g c a (g a j l p.1 k) o p.1
    rw [uL, uL] at this
    simpa [uT, p, o, n, p.2.1.symm, p.2.2.symm, k, Ne.symm n, W.smul_mem_iff m] using this
  refine Y fun i n _ ↦ ?_
  by_cases o : i = j
  · have ⟨a, p⟩ := (by decide : ∀ d : Fin 16, ∃ a, a ≠ 0 ∧ a ≠ d) j
    have := g i a (t a p.2 p.1) n p.1
    simpa [uT, o, p, p.2.symm] using this
  · exact t i o n

theorem sp_irr (h : I (ρ σ) W) : W = ⊥ ∨ W = Λ ∨ W = ⊤ := by
  have g p r {v} (i : v ∈ W) (j : p ≠ 8) (k : r ≠ 0) : u v r • T p + (s p r * u v (p + 8)) • T (r + 8) ∈ W := by
    have := h (single p r 1 + single (r + 8) (p + 8) (s p r)) ⟨R.2 fun i l ↦ ?_, fun i l ↦ ?_⟩ v i
    · simpa only [q, one_mul] using this
    · simp only [Matrix.add_apply, single_apply]
      grind [D, S]
    · simp [single_apply, k, D', j]
  have a {v r} (i : v ∈ W) (j : r ≠ 0) (k : r ≠ 8) (l : u v r ≠ 0) : T (r + 8) ∈ W := by
    have := g (r + 8) r i (by simp [D', j]) j
    rw [D, ← add_smul] at this
    exact (W.smul_mem_iff (by grind [S, D])).1 this
  refine or_iff_not_imp_left.2 fun k ↦ ?_
  have ⟨v, l, p, r, m⟩ := N k
  have t c (n : c ≠ 0) (o : c ≠ 8) : T c ∈ W := by
    by_cases q : p = 8
    · subst q
      have e : T ((8 : Fin 16) + 8) = 0 := funext fun i ↦ if_neg i.succ_ne_zero
      simpa only [e, smul_zero, add_zero, W.smul_mem_iff m] using g c 8 l o (by decide)
    have i := a l r q m
    by_cases w : c = p
    · simpa [D, w] using a (r := p + 8) i (by simp [D', q]) (by simp [D', r]) (by simp [uT, D', q])
    simpa [uT, D', w, q] using g c (p + 8) i o (by simp [D', q])
  by_cases n : W ≤ Λ
  · exact .inl (le_antisymm n fun x o ↦ Y fun p i j ↦ t p i fun k ↦ j (k ▸ o))
  have ⟨w, i, j⟩ := SetLike.not_le_iff_exists.1 n
  have : T 8 ∈ W := by
    have : (1 : ℝ) • w + (-u w 8) • T 8 ∈ W := Y fun p k l ↦ by
      by_cases o : p = 8
      · rw [uL, uT, o] at l
        simp at l
      · exact t p k o
    have := W.sub_mem (W.smul_mem 1 i) this
    simp at this
    exact (W.smul_mem_iff j).1 this
  refine .inr (eq_top_iff.2 fun x _ ↦ Y fun p i _ ↦ ?_)
  by_cases o : p = 8 <;> simp_all

theorem OMA.solution : type_of% @OMA.S_mo_74660.main := by
  have b : ∀ x, μ x (χ 0) = 0 := by
    intro x
    ext k
    fin_cases k <;> simp [μ, χ, μ₄, χ₄]
  refine ⟨⟨(so _).trans (by decide +kernel), so', (so _).trans (by decide +kernel), E _ 1 (by simp) (by simp [finrank_matrix]), sl', sp, sp', by rw [so]; decide +kernel⟩, ⟨?_, fun x y ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_, ?_, fun x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩, fun W ↦ so_irr, fun W h ↦ so_irr fun A i ↦ h A ⟨?_, i.2⟩, fun A h v i ↦ ?_, E (LinearMap.proj (φ := fun _ : Fin 15 ↦ ℝ) 7) 1 (by simp) (by simp), fun W ↦ sp_irr⟩
  · simp
  · ext k
    · simp [β]
    · fin_cases k <;> simp [β, μ, χ, μ₄, χ₄] <;> ring
  iterate 2 ext <;> simp [β, b]
  · refine ⟨(Pi.single 0 1, 0), (Pi.single 1 1, 0), fun h ↦ ?_⟩
    have := congr(($h).2 0)
    simp [β, μ, χ, μ₄, χ₄] at this
  · have a := congrFun congr(($(h (Pi.single 0 1, 0))).2)
    have b := congr(($(h (Pi.single 1 1, 0))).2 0)
    simp [β, μ, χ, μ₄, χ₄, Fin.forall_fin_succ] at a b
    ext k
    fin_cases k <;> simp_all
  · intro y
    ext k
    · rfl
    · fin_cases k <;> simp [β, h, μ, μ₄, χ₄]
  · have := congrArg trace i.1
    rw [trace_transpose, trace_neg, self_eq_neg] at this
    exact this
  · refine sum_eq_zero fun j _ ↦ ?_
    by_cases k : j = 7
    · exact k ▸ mul_eq_zero_of_right _ i
    · rw [R.1 h.1]
      simp [h.2 (j.succ + 8) (by revert j; decide)]
