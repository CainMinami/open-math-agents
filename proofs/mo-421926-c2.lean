import OMAStatements.S_mo_421926_c2
import Mathlib.Init

open OMA.S_mo_421926_c2

private theorem componentBound (l : List Nat) (b : Nat) (h : b ∈ l) :
    b ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons c rest ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with he | hb
    · omega
    · have hrest := ih hb
      omega

theorem OMA.solution : type_of% @OMA.S_mo_421926_c2.main := by
  intro d a ha k
  constructor
  · intro i
    have h1 : k + 1 ≤ (k + 1) ^ 2 := Nat.le_pow (by decide)
    have h2 := Nat.le_mul_of_pos_left ((k + 1) ^ 2) (ha i)
    omega
  intro B hB
  constructor
  · intro u v huv
    funext i
    apply Fin.ext
    have h := congrFun huv i
    unfold decode at h
    omega
  intro x
  constructor
  · intro hx
    have hb (i : Fin d) : (x i).natAbs ≤ B i := by
      have hsmall : a i * (x i).natAbs ^ 2 ≤ k := by
        rw [← hx, value]
        apply componentBound
        exact List.mem_ofFn.mpr ⟨i, rfl⟩
      apply Nat.le_of_not_lt
      intro h
      have hbig := Nat.mul_le_mul_left (a i) (Nat.pow_le_pow_left h 2)
      exact Nat.not_lt_of_ge (Nat.le_trans hbig hsmall) (hB i)
    let u : Box B := fun i => ⟨(x i + (B i : Int)).toNat, by have := hb i; omega⟩
    have hu : decode B u = x := by
      funext i
      change (((x i + (B i : Int)).toNat : Nat) : Int) - (B i : Int) = x i
      have := hb i
      omega
    exact ⟨u, by rw [hu, hx], hu⟩
  · rintro ⟨u, hu, rfl⟩
    exact hu
