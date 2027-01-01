import OMAStatements.S_mo_34936_c2

open OMA.S_mo_34936_c2
namespace MatrixWords
noncomputable section

variable {r d : ℕ} {K : Type} [Field K]
abbrev Mat (K : Type) (r d : ℕ) := Matrix (Index r d) (Index r d) K
abbrev FA (K : Type) [Field K] (r : ℕ) := FreeAlgebra K (Fin r)

def shift (K : Type) [Field K] (d : ℕ) (l : List (Fin r)) : Mat K r d :=
  Matrix.of fun i j => if i.val = l ++ j.val then 1 else 0

def gen (K : Type) [Field K] (d : ℕ) (x : Fin r) : Mat K r d := shift K d [x]

variable [Fintype (Index r d)]

theorem shift_mul (u v : List (Fin r)) :
    shift K d u * shift K d v = shift K d (u ++ v) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [shift, Matrix.of_apply, List.append_assoc]
  by_cases h : (v ++ j.val).length ≤ d
  · let k : Index r d := ⟨v ++ j.val, h⟩
    rw [Finset.sum_eq_single k]
    · simp [k]
    · intro a _ ha
      have hn : a.val ≠ v ++ j.val := fun e => ha (Subtype.ext e)
      simp [hn]
    · simp
  · have hn : ∀ a : Index r d, a.val ≠ v ++ j.val := by
      intro a e
      exact h (e ▸ a.property)
    have hi : i.val ≠ u ++ (v ++ j.val) := by
      intro e
      have ht := i.property
      rw [e, List.length_append] at ht
      omega
    simp [hn, hi]

def mono (K : Type) [Field K] (l : List (Fin r)) : FA K r :=
  (l.map (FreeAlgebra.ι K : Fin r → FreeAlgebra K (Fin r))).prod

theorem lift_mono (l : List (Fin r)) :
    FreeAlgebra.lift K (gen K d) (mono K l) = shift K d l := by
  induction l with
  | nil =>
    ext i j
    simp [mono, shift, Matrix.one_apply, Subtype.ext_iff]
  | cons a l ih =>
    rw [show mono K (a :: l) = FreeAlgebra.ι K a * mono K l by simp [mono],
      map_mul, FreeAlgebra.lift_ι_apply, ih, gen, shift_mul]
    rfl

inductive Homog (K : Type) [Field K] (r : ℕ) : ℕ → FA K r → Prop
  | word (l : List (Fin r)) : Homog K r l.length (mono K l)
  | diff {n a b} : Homog K r n a → Homog K r n b → Homog K r n (a - b)

theorem prod_homog {m n : ℕ} {a b : FA K r} (ha : Homog K r m a) (hb : Homog K r n b) :
    Homog K r (m+n) (a*b) := by
  induction ha with
  | diff _ _ ia ib => rw [sub_mul]; exact .diff ia ib
  | word u =>
    induction hb with
    | diff _ _ ia ib => rw [mul_sub]; exact .diff ia ib
    | word v => simpa [mono] using Homog.word (r := r) (K := K) (u ++ v)

theorem eval_homog (w : Word r) :
    Homog K r w.degree (w.eval (FreeAlgebra.ι K : Fin r → FreeAlgebra K (Fin r))) := by
  induction w with
  | letter x => simpa [mono, Word.eval, Word.degree] using Homog.word (K := K) [x]
  | bracket u v iu iv =>
    simp only [Word.eval, Word.degree]
    exact .diff (prod_homog iu iv) (Nat.add_comm v.degree u.degree ▸ prod_homog iv iu)

theorem eval_map (w : Word r) :
    FreeAlgebra.lift K (gen K d) (w.eval (FreeAlgebra.ι K : Fin r → FreeAlgebra K (Fin r))) = w.eval (gen K d) := by
  induction w <;> simp_all [Word.eval, FreeAlgebra.lift_ι_apply]

theorem high (w : Word r) (h : d < w.degree) : w.eval (gen K d) = 0 := by
  rw [← eval_map]
  suffices ∀ {n : ℕ} {a : FA K r}, Homog K r n a → d < n →
      FreeAlgebra.lift K (gen K d) a = 0 from this (eval_homog w) h
  intro n a ha
  induction ha with
  | diff _ _ ia ib =>
    intro hn
    rw [map_sub, ia hn, ib hn, sub_zero]
  | word l =>
    intro hl
    rw [lift_mono]
    ext i j
    have hn : i.val ≠ l ++ j.val := by
      intro e
      have ht := i.property
      rw [e, List.length_append] at ht
      omega
    simp [shift, hn]

/-- Read off the coefficients from the column indexed by the empty word. -/
def decode : Mat K r d →ₗ[K] FA K r where
  toFun A := ∑ i : Index r d, A i ⟨[], Nat.zero_le d⟩ • mono K i.val
  map_add' A B := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c A := by simp [Finset.smul_sum, mul_smul]

theorem recover {n : ℕ} {a : FA K r} (ha : Homog K r n a) (h : n ≤ d) :
    decode (FreeAlgebra.lift K (gen K d) a) = a := by
  induction ha with
  | diff _ _ ia ib => rw [map_sub, map_sub, ia h, ib h]
  | word l =>
    rw [lift_mono]
    change (∑ i : Index r d, shift K d l i ⟨[], Nat.zero_le d⟩ • mono K i.val) = _
    rw [Finset.sum_eq_single (⟨l, h⟩ : Index r d)]
    · simp [shift]
    · intro i _ hi
      have hn : i.val ≠ l := fun e => hi (Subtype.ext e)
      simp [shift, hn]
    · simp

abbrev letters (K : Type) [Field K] (r : ℕ) : Fin r → FA K r := FreeAlgebra.ι K

theorem recover_piece {a : FA K r} (ha : a ∈ piece K (letters K r) d) :
    decode (FreeAlgebra.lift K (gen K d) a) = a := by
  unfold piece at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact recover (eval_homog w) hw
  | zero => simp
  | add x y _ _ ix iy => rw [map_add, map_add, ix, iy]
  | smul c x _ ix => rw [map_smul, map_smul, ix]

theorem image_piece :
    (piece K (letters K r) d).map (FreeAlgebra.lift K (gen K d)).toLinearMap =
      piece K (gen K d : Fin r → Mat K r d) d := by
  unfold piece
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, (eval_map w).symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, eval_map w⟩

theorem closed (A : Mat K r d) (ha : A ∈ piece K (gen K d) d)
    (B : Mat K r d) (hb : B ∈ piece K (gen K d) d) :
    A * B - B * A ∈ piece K (gen K d) d := by
  let S := piece K (gen K d : Fin r → Mat K r d) d
  unfold piece at ha hb
  induction ha using Submodule.span_induction with
  | zero => simp
  | add x y _ _ ix iy =>
    rw [add_mul, mul_add, add_sub_add_comm]
    exact S.add_mem ix iy
  | smul c x _ ix =>
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact S.smul_mem c ix
  | mem x hx =>
    obtain ⟨u, _, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | zero => simp
    | add x y _ _ ix iy =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact S.add_mem ix iy
    | smul c x _ ix =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact S.smul_mem c ix
    | mem y hy =>
      obtain ⟨v, _, rfl⟩ := hy
      change (Word.bracket u v).eval (gen K d) ∈ S
      by_cases h : (Word.bracket u v).degree ≤ d
      · exact Submodule.subset_span ⟨_, h, rfl⟩
      · rw [high _ (lt_of_not_ge h)]
        exact S.zero_mem

end
end MatrixWords

open MatrixWords in
theorem OMA.solution : type_of% @OMA.S_mo_34936_c2.main := by
  intro K _ _ r d
  let inst : Fintype (Index r d) := (List.finite_length_le (Fin r) d).fintype
  refine ⟨inferInstance, gen K d, high, ⟨?_, ?_, ?_⟩, closed⟩
  · intro a ha
    change FreeAlgebra.lift K (gen K d) a ∈ piece K (gen K d) d
    rw [← image_piece]
    exact ⟨a, ha, rfl⟩
  · intro a ha b hb e
    exact (recover_piece ha).symm.trans ((congrArg decode e).trans (recover_piece hb))
  · intro b hb
    change b ∈ piece K (gen K d) d at hb
    rw [← image_piece] at hb
    exact hb
