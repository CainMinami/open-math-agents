import OMAStatements.S_arxiv_1902_01291_c2
import Mathlib

namespace W1902c2

open OMA.S_arxiv_1902_01291_c2

theorem runs_fail (α : Type) (W : ℕ → α) (h : ∀ L : ℕ, ∃ i, ∀ j < L, W (i + j) = W i) :
    ¬ HasLinearAntiPowers W := by
  rintro ⟨C, hC⟩
  obtain ⟨i, hi⟩ := h (4 * C + 1)
  obtain ⟨m, hm, hpos, hanti⟩ := hC i 2 (by norm_num)
  obtain ⟨x, hx, hne⟩ := hanti 0 (by norm_num) 1 (by norm_num) (by norm_num)
  apply hne
  have h1 := hi (0 * m + x) (by nlinarith)
  have h2 := hi (1 * m + x) (by nlinarith)
  rw [← add_assoc] at h1 h2
  rw [h1, h2]

theorem sq_true (n : ℕ) : squareWord (n * n) = true := by
  simp [squareWord, Nat.sqrt_eq]

theorem sq_false (n x : ℕ) (h1 : n * n < x) (h2 : x < (n + 1) * (n + 1)) :
    squareWord x = false := by
  have hs : Nat.sqrt x = n := by
    rw [eq_comm, Nat.eq_sqrt]; exact ⟨h1.le, h2⟩
  simp only [squareWord, hs, decide_eq_false_iff_not]
  omega

theorem sq_runs : ∀ L : ℕ, ∃ i, ∀ j < L, squareWord (i + j) = squareWord i := by
  intro L
  refine ⟨L * L + 1, fun j hj => ?_⟩
  rw [sq_false L (L * L + 1 + j) (by omega) (by nlinarith),
    sq_false L (L * L + 1) (by omega) (by nlinarith)]

theorem sq_aper : ¬ EventuallyPeriodic squareWord := by
  rintro ⟨N, p, hp, h⟩
  set n := N + p with hn
  have hN : N ≤ n * n := by nlinarith
  have e := h (n * n) hN
  rw [sq_true, sq_false n (n * n + p) (by omega) (by nlinarith)] at e
  exact Bool.false_ne_true e

theorem per_mod (α : Type) (W : ℕ → α) (N p : ℕ) (h : ∀ n ≥ N, W (n + p) = W n) :
    ∀ t n, N ≤ n → W (n + p * t) = W n := by
  intro t
  induction t with
  | zero => intro n _; simp
  | succ t ih =>
    intro n hn
    rw [mul_add, mul_one, ← add_assoc, h _ (by omega), ih n hn]

theorem per_eq (α : Type) (W : ℕ → α) (N p : ℕ) (h : ∀ n ≥ N, W (n + p) = W n)
    (x y : ℕ) (hx : N ≤ x) (hy : N ≤ y) (hxy : x % p = y % p) : W x = W y := by
  rcases le_total x y with hle | hle
  · have hd : p ∣ y - x := (Nat.modEq_iff_dvd' hle).mp hxy
    obtain ⟨t, ht⟩ := hd
    have : y = x + p * t := by omega
    rw [this, per_mod α W N p h t x hx]
  · have hd : p ∣ x - y := (Nat.modEq_iff_dvd' hle).mp hxy.symm
    obtain ⟨t, ht⟩ := hd
    have : x = y + p * t := by omega
    rw [this, per_mod α W N p h t y hy]

theorem lin_aper (α : Type) (W : ℕ → α) (hW : HasLinearAntiPowers W) :
    ¬ EventuallyPeriodic W := by
  rintro ⟨N, p, hp, h⟩
  obtain ⟨C, hC⟩ := hW
  obtain ⟨m, -, hpos, hanti⟩ := hC N (p + 1) (by omega)
  have hcard : Fintype.card (Fin p) < Fintype.card (Fin (p + 1)) := by simp
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun a : Fin (p + 1) => (⟨(a.1 * m) % p, Nat.mod_lt _ hp⟩ : Fin p)) hcard
  simp only [Fin.mk.injEq] at heq
  obtain ⟨x, -, hne⟩ := hanti a.1 a.2 b.1 b.2 (fun e => hab (Fin.ext e))
  apply hne
  apply per_eq α W N p h _ _ (by omega) (by omega)
  rw [Nat.add_mod, Nat.add_mod N, heq, ← Nat.add_mod N, ← Nat.add_mod]

end W1902c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_01291_c2.main :=
  ⟨W1902c2.runs_fail, ⟨W1902c2.sq_aper, W1902c2.runs_fail Bool _ W1902c2.sq_runs⟩, W1902c2.lin_aper⟩
