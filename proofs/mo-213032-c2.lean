import OMAStatements.S_mo_213032_c2
import Mathlib.Init

open OMA.S_mo_213032_c2

private theorem flatSize {V : Type} (xs : List V) (f : V → List V) (b : Nat)
    (h : ∀ x ∈ xs, (f x).length = b) : (xs.flatMap f).length = xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, h x (by simp),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons, Nat.succ_mul]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_213032_c2.main := by
  intro V _ L N d n hd _ _ reg sym x B nd mem
  have size (k : Nat) (p y : V) (edge : y ∈ N p) :
      (branch N k p y).length = geom (d-1) (k+1) := by
    induction k generalizing p y with
    | zero => simp [branch, geom]
    | succ k ih =>
      rw [branch, List.length_cons,
        flatSize _ _ (geom (d-1) (k+1)) (fun z hz => ih y z (List.mem_of_mem_erase hz)),
        List.length_erase_of_mem (sym p y edge), (reg y).2.2, show geom (d-1) (k+1+1) = 1 + (d-1)*geom (d-1) (k+1) from rfl]
      omega
  have card (r : Nat) : (ball N x r).length = moore d r := by
    cases r with
    | zero => simp [ball, moore, geom]
    | succ k =>
      rw [ball, List.length_cons, flatSize _ _ (geom (d-1) (k+1)) (size k x),
        (reg x).2.2, moore]
      omega
  have hb : B.length ≤ moore d n := by
    rw [← card]
    exact nd.length_le_of_subset (fun {y} hy => (mem y).mp hy)
  refine ⟨hb, ?_⟩
  intro hhalf
  have e : moore d (n+1) = 2*moore d n + (2+(d-3)*moore d n) := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le hd
    subst d
    unfold moore
    rw [show geom (3+u-1) (n+1) = 1 + (3+u-1)*geom (3+u-1) n from rfl, show 3+u-1 = u+2 by omega, show 3+u-3 = u by omega]
    grind
  omega
