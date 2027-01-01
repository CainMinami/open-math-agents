import OMAStatements.S_mo_144074
import Mathlib

/-! As in the previous proof, products of gamma matrices are computed entry by entry with the flip `w` and the sign prefix `p`, and the chirality is the
product of the pairs `γ (2 i) * γ (2 i + 1)`. New: the only fact needed on ordered products is `γ a * c S = (-1) ^ (|S| + [a ∈ S]) • (c S * γ a)`.
For `S ≠ T` some `a` gives opposite signs, so `tr ((c S)ᴴ * c T) = 2 ^ n` if `S = T` and `0` otherwise. This orthogonality gives both the supertrace
formula and the linear independence, with no rule for `c S * c T`. -/

open OMA.S_mo_144074 Finset Matrix Function Complex
open OMA.S_mo_144074 renaming gammaMat → γ, cliffProd → κ, chirality → χ, totalSign → τ, bitSign → β

variable {n : ℕ} (k m : Fin n) (a b : Fin (2 * n)) (r s : Fin n → Bool) (l : List (Fin (2 * n)))

def w := update s k !s k

def p (k : ℕ) (s : Fin n → Bool) : ℂ := ∏ j : Fin n, if j.1 < k then β s j else 1

def K : Fin n := ⟨a.1 / 2, by omega⟩

def u (x : Bool) : ℂ := if a.1 % 2 = 0 then 1 else if x then -I else I

theorem P k : p k (w m s) = (if m.1 < k then -1 else 1) * p k s := by
  trans ∏ j, (if j = m then (if m.1 < k then -1 else 1) else 1) * if j.1 < k then β s j else 1
  · refine prod_congr rfl fun j _ ↦ ?_
    simp only [β, w, Function.update_apply]
    grind
  simp only [p, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]

theorem Q k : p k s * p k s = 1 := by
  simp only [p, ← prod_mul_distrib, β]
  exact prod_eq_one (by grind)

theorem R k : star (p k s) = p k s := by
  simp [p, β, apply_ite]

theorem W : w k (w k s) = s := by simp [w]

theorem W' : w k (w m s) = w m (w k s) := by
  ext j
  simp only [w, Function.update_apply]
  grind

theorem g : γ n a r s = if r = w (K a) s then p (K a) s * u a (s (K a)) else 0 := rfl

theorem M : (γ n a * γ n b) r s = if r = w (K a) (w (K b) s) then p (K a) (w (K b) s) * u a (w (K b) s (K a)) * (p (K b) s * u b (s (K b))) else 0 := by
  simp [mul_apply, g]

theorem G : γ n a * γ n b + γ n b * γ n a = if a = b then (2 : ℂ) • 1 else 0 := by
  ext r s
  have t : K a = K b → a.1 % 2 = b.1 % 2 → a = b := by grind [K]
  trans if a = b ∧ r = s then 2 else 0
  swap
  · split_ifs <;> simp_all [one_apply]
  rw [Matrix.add_apply, M, M, W' (K b), P, P]
  have := Q s (K a)
  have := Q s (K b)
  obtain i | i := eq_or_ne (K a) (K b)
  · simp [i, W] at *
    simp [w, u]
    grind [I_mul_I]
  simp [w, i, i.symm]
  grind

theorem H : (γ n a)ᴴ = γ n a := by
  ext r s
  rw [conjTranspose_apply, g, g]
  by_cases h : r = w (K a) s
  · simp [h, W, R, P]
    simp [u, w]
    split_ifs <;> simp_all
  · grind [star_zero, W]

theorem c S : κ n S = ((S.sort (· ≤ ·)).map (γ n)).prod := by
  simp [κ, List.prod_eq_foldl, List.foldl_map]

theorem G' : γ n a * γ n a = 1 := by
  simpa [← two_smul ℂ] using G a a

theorem C : χ n = (-I) ^ n • κ n univ := by
  have h (i : Fin n) : γ n ⟨2 * i, by omega⟩ * γ n ⟨2 * i + 1, by omega⟩ = diagonal fun s ↦ I * β s i := by
    ext r s
    rw [M]
    have := Q s i
    simp [K, u, W, P, diagonal_apply, β, Nat.mul_add_div]
    grind
  rw [c, Fin.sort_univ, ← List.ofFn_eq_map, List.ofFn_mul']
  have := map_list_prod (diagonalRingHom _ ℂ) (List.ofFn fun (i : Fin n) s ↦ I * β s i)
  simp [List.map_ofFn, List.prod_ofFn, Function.comp_def] at this
  simp [List.prod_flatten, List.map_ofFn, Function.comp_def, h, ← this, χ, ← diagonal_smul, funext_iff, τ, prod_mul_distrib, ← mul_assoc, ← mul_pow]

theorem E S : γ n a * κ n S = (-1 : ℂ) ^ (S.card + if a ∈ S then 1 else 0) • (κ n S * γ n a) := by
  suffices ∀ l : List _, γ n a * (l.map (γ n)).prod = (-1 : ℂ) ^ (l.length + l.count a) • ((l.map (γ n)).prod * γ n a) by
    simp [c, this, (sort_nodup _ _).count]
  intro l
  induction l with
  | nil => simp
  | cons b l h =>
    obtain rfl | i := eq_or_ne a b
    · have := congrArg (γ n a * ·) h
      simpa [pow_add, mul_assoc] using this
    have t := G a b
    simp [i, add_eq_zero_iff_eq_neg] at t
    simp [← mul_assoc, t]
    simp [mul_assoc, h, pow_add, List.count_cons, i.symm]

theorem O S T : ((κ n S)ᴴ * κ n T).trace = if S = T then 2 ^ n else 0 := by
  split_ifs with h
  · have : κ n T ∈ unitary (Matrix _ _ ℂ) := c T ▸ list_prod_mem (by simp [Unitary.mem_iff, star_eq_conjTranspose, H, G'])
    simp [h, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem this]
  have ⟨a, i⟩ : ∃ a, Odd (S.card + (if a ∈ S then 1 else 0) + (T.card + if a ∈ T then 1 else 0)) := by
    by_contra! i
    simp [Nat.odd_iff] at i
    by_cases j : (S.card + T.card) % 2 = 0
    · exact h (by ext a; grind [i a])
    have : T = Sᶜ := by ext a; grind [i a, mem_compl]
    have := card_compl S
    have := card_le_univ S
    simp_all
  have k := congrArg (·ᴴ) (E a S)
  simp [H] at k
  have : ((κ n S)ᴴ * (γ n a * γ n a) * κ n T).trace = -((κ n S)ᴴ * κ n T).trace := by
    rw [← mul_assoc, k, mul_assoc, E, smul_mul_smul_comm, ← pow_add, i.neg_one_pow, mul_assoc, trace_smul, trace_mul_comm]
    simp [mul_assoc, G']
  simpa [G', self_eq_neg] using this

theorem t : τ = p (n := n) n := by
  ext
  simp [τ, p]

theorem OMA.solution : type_of% @OMA.S_mo_144074.main := by
  intro n
  have b : (χ n)ᴴ = χ n := by simp [χ, t, Pi.star_def, R]
  refine ⟨G, fun a ↦ ⟨H a, G' a⟩, ⟨by simp [χ, t, Q], b, fun a ↦ ?_⟩, fun A h ↦ ?_, fun A B x y h i ↦ ?_, C, fun S ↦ ?_, ?_⟩
  · simp [C, E, pow_add, pow_mul]
  · have := trace_mul_comm A (χ n)
    simp_all [supertrace, self_eq_neg]
  · have u := trace_mul_cycle (χ n) B A
    have v := trace_mul_cycle (χ n) A B
    cases x <;> cases y <;> simp [supertrace, mul_sub, mul_add, ← mul_assoc, h, i] at u v ⊢ <;> grind
  · rw [supertrace, ← b, C]
    simp [O, eq_comm]
  refine linearIndependent_iff'.2 fun s g h i j ↦ ?_
  simpa [mul_sum, O, j] using congrArg (fun A ↦ ((κ n i)ᴴ * A).trace) h
