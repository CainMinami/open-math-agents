import OMAStatements.S_mo_430264_c2
import Mathlib

namespace W6h
open OMA.S_mo_430264_c2

lemma alt_sum {K : Type} [Field K] (n : ℕ) (c : K) :
    ∑ j : Fin n, (-1 : K) ^ (j : ℕ) * c = if Even n then 0 else c := by
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (-1 : K) ^ j), neg_one_geom_sum]
  split_ifs <;> simp

lemma contract_const {A : Type} [Ring A] {e : A} (he : e * e = e) {n : ℕ} (j : Fin (n + 1)) :
    j.contractNth (· * ·) (fun _ => e) = fun _ : Fin n => e := by
  ext i
  simp only [Fin.contractNth]
  split_ifs <;> simp [he]

lemma b_const {A K : Type} [Ring A] [Field K] {e : A} (he : e * e = e) {n : ℕ} (hn : Odd n)
    (φ : (Fin (n + 1) → A) → K) : b φ (fun _ => e) = φ fun _ => e := by
  have h1 : (Fin.cons e fun _ : Fin n => e : Fin (n + 1) → A) = fun _ => e := by
    ext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp
  have h2 : Even (n + 1) := hn.add_one
  simp only [b, contract_const he, he]
  rw [alt_sum, if_pos h2, h2.neg_one_pow, h1]
  ring

lemma contract_zero {A : Type} [Ring A] (e y : A) {n : ℕ} :
    (0 : Fin (n + 2)).contractNth (· * ·) (Fin.cons y fun _ => e : Fin (n + 2) → A)
      = (Fin.cons (y * e) fun _ => e : Fin (n + 1) → A) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.contractNth]
  · simp [Fin.contractNth]

lemma contract_succ {A : Type} [Ring A] {e : A} (he : e * e = e) (y : A) {n : ℕ} (j : Fin (n + 1)) :
    j.succ.contractNth (· * ·) (Fin.cons y fun _ => e : Fin (n + 2) → A)
      = (Fin.cons y fun _ => e : Fin (n + 1) → A) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.contractNth]
  · simp only [Fin.contractNth, ← Fin.succ_castSucc, Fin.cons_succ, he]
    split_ifs <;> rfl

lemma slot_zero {A K : Type} [Ring A] [Field K] [Algebra K A] {e : A} (he : e * e = e) {n : ℕ}
    (hn : Even n) (φ : MultilinearMap K (fun _ : Fin (n + 1) => A) K) (h : ∀ a, b φ a = 0)
    (x : A) (hx : e * x + x * e = x) : φ (Fin.cons x fun _ => e) = 0 := by
  have hexe : e * x * e = 0 := by
    have h1 := congrArg (fun z => e * z) hx
    simp only [mul_add, ← mul_assoc, he] at h1
    simpa using h1
  have h1 := h (Fin.cons (e * x - x * e) fun _ => e)
  have h3 : ∀ u v : A, φ (Fin.cons (u - v) fun _ => e)
      = φ (Fin.cons u fun _ => e) - φ (Fin.cons v fun _ => e) := by
    intro u v
    have := φ.map_update_sub (fun _ => e) 0 u v
    have hc : ∀ w : A, (Fin.cons w fun _ => e : Fin (n + 1) → A) = Function.update (fun _ => e) 0 w := by
      intro w; ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    simpa only [hc] using this
  have hl : (Fin.cons (e * x - x * e) fun _ => e : Fin (n + 2) → A) (Fin.last (n + 1)) = e := by
    rw [← Fin.succ_last, Fin.cons_succ]
  unfold b at h1
  rw [Fin.sum_univ_succ, hl, (Even.add_one hn).neg_one_pow] at h1
  simp only [Fin.cons_succ, Fin.cons_zero, Fin.castSucc_zero, contract_zero, ← Fin.succ_castSucc,
    contract_succ he, Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ, mul_neg, mul_one,
    neg_mul, Finset.sum_neg_distrib, alt_sum, if_pos hn, neg_zero, add_zero] at h1
  rw [← sub_eq_add_neg, ← h3] at h1
  have e1 : (e * x - x * e) * e - e * (e * x - x * e) = -x := by
    have e2 : (e * x - x * e) * e - e * (e * x - x * e)
        = e * x * e - x * (e * e) - (e * e) * x + e * x * e := by noncomm_ring
    rw [e2, hexe, he]
    calc 0 - x * e - e * x + 0 = -(e * x + x * e) := by abel
      _ = -x := by rw [hx]
  rw [e1] at h1
  have h4 := h3 0 x
  rw [zero_sub, h1, φ.map_coord_zero 0 (by simp), zero_sub] at h4
  exact neg_eq_zero.1 h4.symm

lemma slots {A K : Type} [Ring A] [Field K] [Algebra K A] {e : A} (he : e * e = e) {n : ℕ}
    (hn : Even n) (φ : MultilinearMap K (fun _ : Fin (n + 1) => A) K) (hc : IsCyclic φ)
    (h : ∀ a, b φ a = 0) (x : A) (hx : e * x + x * e = x) (i : Fin (n + 1)) :
    φ (Function.update (fun _ => e) i x) = 0 := by
  have h0 : φ (Function.update (fun _ => e) 0 x) = 0 := by
    rw [← slot_zero he hn φ h x hx]
    congr 1
    ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have hstep : ∀ i : Fin (n + 1), φ (Function.update (fun _ => e) (i + 1) x)
      = φ (Function.update (fun _ => e) i x) := by
    intro i
    have h1 := hc (Function.update (fun _ => e) (i + 1) x)
    rw [hn.neg_one_pow, one_mul] at h1
    rw [← h1]
    congr 1
    ext j
    simp [Function.update_apply]
  refine Fin.induction (by simpa using h0) (fun k ih => ?_) i
  rw [← Fin.coeSucc_eq_succ, hstep, ih]

end W6h

theorem OMA.solution : type_of% @OMA.S_mo_430264_c2.main := by
  intro K _ _
  refine ⟨fun A _ _ e he n => ⟨fun hn φ h => ?_, fun hn ψ hc => ?_, fun hn φ hc h x hx i =>
    W6h.slots he hn φ hc h x hx i⟩, fun Γ _ _ e he => ?_⟩
  · exact (W6h.b_const he hn φ).symm.trans (h _)
  · rw [W6h.b_const he hn]
    have h1 := hc fun _ => e
    rw [hn.neg_one_pow] at h1
    have h2 : (2 : K) * ψ (fun _ => e) = 0 := by linear_combination h1
    simpa using h2
  · have h1 : e * (e - 1) = 0 := by rw [mul_sub, he, mul_one, sub_self]
    rcases mul_eq_zero.1 h1 with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
