import OMAStatements.S_mo_345253_c2

open OMA.S_mo_345253_c2
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval)

namespace TraceProof

variable {A B : Type} [PartialOrder A] [PartialOrder B]

private theorem finiteTest (a : Presentation A) (b : Presentation B)
    (s : Set (A × Bᵒᵈ)) (hs : s.Finite)
    (hr : s ⊆ Set.range a.basis ×ˢ Set.range (fun j => OrderDual.toDual (b.basis j))) :
    PrimrecPred fun p : ℕ × ℕ =>
      ∃ z ∈ s, z ≤ (a.basis p.1, OrderDual.toDual (b.basis p.2)) := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    have h : PrimrecPred (fun _ : ℕ × ℕ => (0 : ℕ) = 1) :=
      Primrec.eq.comp (Primrec.const _) (Primrec.const _)
    exact h.of_eq fun _ => by simp
  | @insert z t _ _ ih =>
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hr (Set.mem_insert z t)
    have hz : PrimrecPred fun p : ℕ × ℕ =>
        z ≤ (a.basis p.1, OrderDual.toDual (b.basis p.2)) := by
      have h₁ := a.effective.comp (Primrec.const i) (Primrec.fst (β := ℕ))
      have h₂ := b.effective.comp (Primrec.snd (α := ℕ)) (Primrec.const j)
      apply (h₁.and h₂).of_eq
      intro p
      rw [show z = (a.basis i, OrderDual.toDual (b.basis j)) from Prod.ext hi.symm hj.symm]
      rfl
    exact (hz.or (ih (Set.Subset.trans (Set.subset_insert _ _) hr))).of_eq
      fun p => by simp

private theorem positive (a : Presentation A) (b : Presentation B)
    (ha : (Set.range a.basis).IsPWO)
    (hb : (Set.range (fun j => OrderDual.toDual (b.basis j))).IsPWO)
    (f : A → B) (hf : ScottContinuous f) : MapComputable a b f := by
  let r := Set.range a.basis ×ˢ Set.range (fun j => OrderDual.toDual (b.basis j))
  let s := {z : A × Bᵒᵈ | z ∈ r ∧ OrderDual.ofDual z.2 ≤ f z.1}
  have hs : s.IsPWO := (ha.prod hb).mono fun _ h => h.1
  let t := {z | Minimal (· ∈ s) z}
  have ht : t ⊆ s := fun _ h => h.1
  have anti : IsAntichain (· ≤ ·) t := by
    intro x hx y hy ne h
    exact ne (le_antisymm h (hy.2 hx.1 h))
  have fin : t.Finite := anti.finite_of_partiallyWellOrderedOn (hs.mono ht)
  apply (finiteTest a b t fin (fun z h => (ht h).1)).computablePred.to_re.of_eq
  intro p
  constructor
  · rintro ⟨z, hz, hle⟩
    exact le_trans (show b.basis p.2 ≤ OrderDual.ofDual z.2 from hle.2)
      ((ht hz).2.trans (hf.monotone hle.1))
  · intro h
    obtain ⟨z, hz, hmin⟩ := hs.exists_le_minimal
      (a := (a.basis p.1, OrderDual.toDual (b.basis p.2)))
      ⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, h⟩
    exact ⟨z, hmin, hz⟩

private theorem obstruction (a : Presentation A) (b : Presentation B)
    (all : ∀ f : A → B, ScottContinuous f → MapComputable a b f)
    (gap : ∃ i j, b.basis i < b.basis j)
    (e : ℕ → ℕ) (he : Computable e)
    (anti : ∀ m n, a.basis (e m) ≤ a.basis (e n) → m = n) : False := by
  classical
  obtain ⟨i, j, hij⟩ := gap
  let k : Code → ℕ := fun c => e (Encodable.encode c)
  let U := fun x : A => ∃ c : Code, ¬ (eval c 0).Dom ∧ a.basis (k c) ≤ x
  let f := fun x => if U x then b.basis j else b.basis i
  have low (x : A) : b.basis i ≤ f x := by
    unfold f
    split
    · exact hij.le
    · exact le_rfl
  have mono : Monotone f := by
    intro x y hxy
    by_cases h : U x
    · obtain ⟨c, hc, hx⟩ := h
      have hy : U y := ⟨c, hc, hx.trans hxy⟩
      rw [show f x = b.basis j from if_pos ⟨c, hc, hx⟩,
          show f y = b.basis j from if_pos hy]
    · rw [show f x = b.basis i from if_neg h]
      exact low y
  have sc : ScottContinuous f := by
    intro s hn hd x hx
    constructor
    · rintro _ ⟨y, hy, rfl⟩
      exact mono (hx.1 hy)
    · intro z hz
      by_cases h : U x
      · rw [show f x = b.basis j from if_pos h]
        obtain ⟨c, hc, hcx⟩ := h
        obtain ⟨y, hy, hcy⟩ := a.compact _ s x hn hd hx hcx
        have eq : f y = b.basis j := if_pos ⟨c, hc, hcy⟩
        exact hz ⟨y, hy, eq⟩
      · rw [show f x = b.basis i from if_neg h]
        obtain ⟨y, hy⟩ := hn
        exact (low y).trans (hz ⟨y, hy, rfl⟩)
  have hk : Computable k := he.comp Computable.encode
  have re : REPred (fun c => b.basis j ≤ f (a.basis (k c))) :=
    Partrec.comp (all f sc) (hk.pair (Computable.const j))
  apply ComputablePred.halting_problem_not_re 0
  apply re.of_eq
  intro c
  constructor
  · intro h
    by_cases hu : U (a.basis (k c))
    · obtain ⟨d, hd, hdc⟩ := hu
      have eq : d = c := Encodable.encode_injective (anti _ _ hdc)
      exact eq ▸ hd
    · rw [show f (a.basis (k c)) = b.basis i from if_neg hu] at h
      exact (hij.not_ge h).elim
  · intro hc
    have hu : U (a.basis (k c)) := ⟨c, hc, le_rfl⟩
    exact le_of_eq (if_pos hu).symm

end TraceProof

theorem OMA.solution : type_of% @OMA.S_mo_345253_c2.main := by
  refine ⟨fun a b => TraceProof.positive a b, fun a b => TraceProof.obstruction a b, ?_⟩
  intro D _ d h
  by_contra! hall
  have gap : d.basis (2*0) < d.basis (2*0+1) :=
    lt_of_le_not_ge ((h.2.1 0 0).2 le_rfl) (h.2.2.1 0 0)
  exact TraceProof.obstruction d d hall ⟨_, _, gap⟩ _ Primrec.nat_double_succ.to_comp
    fun m n => (h.2.2.2 m n).1
