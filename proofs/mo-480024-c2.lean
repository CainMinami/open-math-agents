import OMAStatements.S_mo_480024_c2
import Mathlib

open CategoryTheory MonoidalCategory OMA.S_mo_480024_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_480024_c2.main := by
  intro M N _ _ S A
  constructor
  · intro H
    have he : ∀ (k : ℕ) (n : N), A.deg n = k → A.act (S.e k) n = n := by
      exact A.e_act
    refine ⟨{ ε := TypeCat.ofHom fun _ => (⟨1, A.deg_one⟩ : {n : N // A.deg n = 0})
              μ := fun p q => TypeCat.ofHom fun x =>
                (⟨x.1.1 * x.2.1, by rw [A.deg_mul, x.1.2, x.2.2]⟩ : {n : N // A.deg n = p.n + q.n})
              μ_natural_left := ?_
              μ_natural_right := ?_
              associativity := ?_
              left_unitality := ?_
              right_unitality := ?_ }, fun _ => rfl, fun _ _ _ _ => rfl⟩
    · intro p q f r
      ext ⟨n, n'⟩
      apply Subtype.ext
      show A.act f.1 n.1 * n'.1 = A.act (f.1 * S.e r.n) (n.1 * n'.1)
      rw [H _ _ _ _ (by rw [f.2.1, n.2]) (by rw [S.deg_e, n'.2]), he _ _ n'.2]
    · intro p q r f
      ext ⟨n, n'⟩
      apply Subtype.ext
      show n.1 * A.act f.1 n'.1 = A.act (S.e r.n * f.1) (n.1 * n'.1)
      rw [H _ _ _ _ (by rw [S.deg_e, n.2]) (by rw [f.2.1, n'.2]), he _ _ n.2]
    · intro p q r
      ext ⟨⟨n, n'⟩, n''⟩
      apply Subtype.ext
      show A.act (S.e (p.n + q.n + r.n)) (n.1 * n'.1 * n''.1) = n.1 * (n'.1 * n''.1)
      rw [he _ _ (by rw [A.deg_mul, A.deg_mul, n.2, n'.2, n''.2]), mul_assoc]
    · intro p
      ext ⟨u, n⟩
      apply Subtype.ext
      show n.1 = A.act (S.e (0 + p.n)) (1 * n.1)
      rw [one_mul, he _ _ (by rw [n.2, Nat.zero_add])]
    · intro p
      ext ⟨n, u⟩
      apply Subtype.ext
      show n.1 = A.act (S.e (p.n + 0)) (n.1 * 1)
      rw [mul_one, he _ _ (by rw [n.2, Nat.add_zero])]
  · rintro ⟨L, _, hμ⟩ m n m' n' h h'
    let p : Cat S := ⟨A.deg n⟩
    let q : Cat S := ⟨A.deg n'⟩
    let f : p ⟶ p := ⟨m, h, rfl⟩
    let g : q ⟶ q := ⟨m', h', rfl⟩
    have key := L.μ_natural (functor A) f g
    have k2 := congrArg (fun t => t ((⟨n, rfl⟩, ⟨n', rfl⟩) : {n : N // A.deg n = p.n} × {n : N // A.deg n = q.n})) key
    have l1 := hμ p q ((functor A).map f ⟨n, rfl⟩) ((functor A).map g ⟨n', rfl⟩)
    have l2 := congrArg ((functor A).map (f ⊗ₘ g)) (hμ p q ⟨n, rfl⟩ ⟨n', rfl⟩)
    have k3 := (l1.symm.trans k2).trans l2
    exact (congrArg Subtype.val k3).symm
