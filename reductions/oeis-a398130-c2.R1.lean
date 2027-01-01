import OMAStatements.S_oeis_a398130_c2

-- Reduction oeis-a398130-c2.R1 of the unique infinite branch problem
-- Credit: @thatoneguy006

namespace OMA.R_oeis_a398130_c2_R1

open OMA.S_oeis_a398130_c2

-- Arbitrarily deep finite paths, with no compatibility between the choices.
def H1 : Prop :=
  ∀ n : ℕ, ∃ b : ℕ → ℕ, b 0 = 3 ∧ b 1 % 6 = 1 ∧
    ∀ i < n, (b (i+1)).Prime ∧ b i < b (i+1) ∧ parent (b (i+1)) = b i

-- At some finite horizon any two paths overlap at or beyond level k.
-- Only the first N edges count. The meeting levels may initially differ.
def H2 : Prop :=
  let path := fun (n : ℕ) (b : ℕ → ℕ) =>
    b 0 = 3 ∧ b 1 % 6 = 1 ∧
    ∀ i < n, (b (i+1)).Prime ∧ b i < b (i+1) ∧ parent (b (i+1)) = b i
  ∀ k : ℕ, ∃ N : ℕ, k ≤ N ∧ ∀ x y, path N x → path N y →
    ∃ i j : ℕ, k ≤ i ∧ i ≤ N ∧ k ≤ j ∧ j ≤ N ∧ x i = y j

-- Rigidity for finite increasing paths with an arbitrary predecessor map.
def H3 : Prop :=
  ∀ (f x y : ℕ → ℕ) (i j : ℕ), x 0 = y 0 →
    (∀ t < i, x t < x (t+1) ∧ f (x (t+1)) = x t) →
    (∀ t < j, y t < y (t+1) ∧ f (y (t+1)) = y t) →
    x i = y j → ∀ k ≤ i, x k = y k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a398130_c2.main := by
  intro finite overlap rigid
  let path := fun (n : ℕ) (b : ℕ → ℕ) =>
    b 0 = 3 ∧ b 1 % 6 = 1 ∧
    ∀ i < n, (b (i+1)).Prime ∧ b i < b (i+1) ∧ parent (b (i+1)) = b i
  change ∀ n, ∃ b, path n b at finite
  dsimp only [H2] at overlap
  unfold H3 at rigid
  choose w hw using finite
  let N (k : ℕ) := (overlap k).choose
  let b (k : ℕ) := w (N k) k
  have stable (k : ℕ) (x : ℕ → ℕ) (hx : path (N k) x) : x k = b k := by
    have hy := hw (N k)
    obtain ⟨i, j, hki, hi, _, hj, meet⟩ :=
      (overlap k).choose_spec.2 x (w (N k)) hx hy
    exact rigid parent x (w (N k)) i j (hx.1.trans hy.1.symm)
      (fun t ht => (hx.2.2 t (lt_of_lt_of_le ht hi)).2)
      (fun t ht => (hy.2.2 t (lt_of_lt_of_le ht hj)).2) meet k hki
  have restrict (n m : ℕ) (h : n ≤ m) : path n (w m) :=
    ⟨(hw m).1, (hw m).2.1, fun i hi => (hw m).2.2 i (lt_of_lt_of_le hi h)⟩
  refine ⟨b, ⟨(hw (N 0)).1, (hw (N 1)).2.1, ?_⟩, ?_⟩
  · intro i
    let m := max (i+1) (max (N i) (N (i+1)))
    have u := stable i (w m) (restrict _ m (by unfold m; omega))
    have v := stable (i+1) (w m) (restrict _ m (by unfold m; omega))
    rw [← u, ← v]
    exact (hw m).2.2 i (by unfold m; omega)
  · intro x hx
    funext k
    exact stable k x ⟨hx.1, hx.2.1, fun i _ => hx.2.2 i⟩

end OMA.R_oeis_a398130_c2_R1
