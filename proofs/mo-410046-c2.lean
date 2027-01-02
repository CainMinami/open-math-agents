import OMAStatements.S_mo_410046_c2
import Mathlib

/-!
Proof of mo-410046-c2, the expansion asked about in https://mathoverflow.net/questions/410046 .
Source of the argument: our own (the thread has only a partial answer and no proof).

Idea. With X = x/(1-x), Y = y/(1-y) one has 1-(x+y) = (1-x)(1-y)(1-XY). Hence the last product of (*) only changes
u, v to u+nw, v+mw and contributes prod (1-X_i Y_j)^(-w), whose Schur expansion has coefficients polynomial in w, of
degree |nu|, with nonzero leading coefficient. The bialternant of x^k (1-x)^(-a-k) is the product of the content
factors of lam/nu times det (1/(l_i-k_j)!). Everything is checked at negative integers u, v, w, where all
sums are finite, and then extended by polynomial identity and specialisation.
-/

open Finset OMA.S_mo_410046_c2

namespace KZ

/-- strictly increasing exponent vectors below `B` -/
noncomputable def sm (B m : ℕ) : Finset (Fin m → ℕ) :=
  open Classical in (Fintype.piFinset fun _ : Fin m => range B).filter StrictMono

def bx (m n Q : ℕ) : Finset (Fin m → Fin n → ℕ) :=
  Fintype.piFinset fun _ => Fintype.piFinset fun _ => range Q

def GG {A : Type} [CommRing A] (p : ℕ → A) (Q : ℕ) {m n : ℕ} (α : Fin m → ℕ) (β : Fin n → ℕ) : A :=
  ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin n), ∑ K ∈ bx m n Q,
    if (∀ i, ∑ j, K i j + (σ i : ℕ) = α i) ∧ (∀ j, ∑ i, K i j + (τ j : ℕ) = β j) then
      ((Equiv.Perm.sign σ : ℤ) : A) * ((Equiv.Perm.sign τ : ℤ) : A) * ∏ i, ∏ j, p (K i j) else 0

/-- alternant -/
def alt {S : Type} [CommRing S] {m : ℕ} (x : Fin m → S) (l : Fin m → ℕ) : S :=
  (Matrix.of fun i j => x i ^ l j).det

def phi {S : Type} [CommRing S] (B : ℕ) (t : S) (k : ℕ) : S := t ^ k * (1 - t) ^ (B - k)

def MM (B l k : ℕ) : ℚ := if k ≤ l then (-1) ^ (l - k) * ((B - k).choose (l - k) : ℚ) else 0

def ee (l k : ℕ) : ℚ := if k ≤ l then 1 / ((l - k).factorial : ℚ) else 0

def qW (W k : ℕ) : ℚ := (-1) ^ k * (W.choose k : ℚ)

/-- exponent vector of a diagram -/
def LL (m : ℕ) (lam : YoungDiagram) (i : Fin m) : ℕ := lam.rowLen (Fin.rev i) + i

def EE (m : ℕ) (lam nu : YoungDiagram) : ℚ :=
  (Matrix.of fun i j : Fin m => ee (LL m lam i) (LL m nu j)).det

noncomputable def pw (k : ℕ) : Polynomial ℚ :=
  Polynomial.C (1 / (k.factorial : ℚ)) * ascPochhammer ℚ k

theorem mem_sm {B m : ℕ} {l : Fin m → ℕ} : l ∈ sm B m ↔ (∀ i, l i < B) ∧ StrictMono l := by
  simp [sm]

theorem anti_zero {m : ℕ} (F : (Fin m → ℕ) → ℚ)
    (hF : ∀ α (σ : Equiv.Perm (Fin m)), F (α ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℚ) * F α)
    (α : Fin m → ℕ) (h : ¬ Function.Injective α) : F α = 0 := by
  simp only [Function.Injective, not_forall] at h
  obtain ⟨i, j, hij, hne⟩ := h
  have h1 := hF α (Equiv.swap i j)
  have h2 : α ∘ (Equiv.swap i j) = α := by
    funext a
    simp only [Function.comp]
    by_cases ha : a = i
    · subst ha; simp [hij]
    · by_cases hb : a = j
      · subst hb; simp [hij]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  rw [h2, Equiv.Perm.sign_swap hne] at h1
  push_cast at h1
  linarith

theorem L1 {S : Type} [CommRing S] [Algebra ℚ S] {m : ℕ} (B : ℕ) (F : (Fin m → ℕ) → ℚ)
    (hF : ∀ α (σ : Equiv.Perm (Fin m)), F (α ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℚ) * F α)
    (g : Fin m → ℕ → S) :
    ∑ α ∈ Fintype.piFinset (fun _ : Fin m => range B), algebraMap ℚ S (F α) * ∏ i, g i (α i)
    = ∑ l ∈ sm B m, algebraMap ℚ S (F l) * (Matrix.of fun i j => g i (l j)).det := by
  classical
  have h1 : ∀ l ∈ sm B m, algebraMap ℚ S (F l) * (Matrix.of fun i j => g i (l j)).det
      = ∑ σ : Equiv.Perm (Fin m), algebraMap ℚ S (F (l ∘ σ)) * ∏ i, g i ((l ∘ σ) i) := by
    intro l _
    rw [← Matrix.det_transpose, Matrix.det_apply', mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [hF, map_mul]
    simp only [Matrix.transpose_apply, Matrix.of_apply, Function.comp, map_intCast]
    ring
  rw [sum_congr rfl h1, ← sum_product']
  symm
  refine sum_of_injOn (fun p => p.1 ∘ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨l, σ⟩ hl ⟨l', σ'⟩ hl' h
    simp only [coe_product, Set.mem_prod, mem_coe, mem_sm] at hl hl' h
    have hr : Set.range l = Set.range l' := by
      have := congrArg Set.range h
      rwa [EquivLike.range_comp, EquivLike.range_comp] at this
    have hl2 : l = l' := (StrictMono.range_inj hl.1.2 hl'.1.2).1 hr
    subst hl2
    have : σ = σ' := Equiv.ext fun i => hl.1.2.injective (congrFun h i)
    rw [this]
  · rintro ⟨l, σ⟩ hl
    simp only [coe_product, Set.mem_prod, mem_coe, mem_sm] at hl
    simp only [mem_coe, Fintype.mem_piFinset, mem_range]
    exact fun i => hl.1.1 _
  · intro α hα hn
    have : F α = 0 := by
      apply anti_zero F hF
      intro hi
      apply hn
      refine ⟨⟨α ∘ Tuple.sort α, (Tuple.sort α)⁻¹⟩, ?_, ?_⟩
      · simp only [coe_product, Set.mem_prod, mem_coe, mem_sm, mem_univ, and_true]
        refine ⟨fun i => ?_, (Tuple.monotone_sort α).strictMono_of_injective
          (hi.comp (Tuple.sort α).injective)⟩
        simpa using (Fintype.mem_piFinset.1 hα) (Tuple.sort α i)
      · funext i; simp [Function.comp]
    rw [this]; simp
  · intro p _; rfl

theorem CB {S : Type} [CommRing S] [Algebra ℚ S] {m : ℕ} (Big : ℕ) (x : Fin m → S)
    (k : Fin m → ℕ) (M : ℕ → ℕ → ℚ) (ph : S → ℕ → S)
    (hp : ∀ i j, ph (x i) (k j) = ∑ l ∈ range Big, algebraMap ℚ S (M l (k j)) * x i ^ l) :
    (Matrix.of fun i j => ph (x i) (k j)).det =
      ∑ l ∈ sm Big m, algebraMap ℚ S (Matrix.of fun i j => M (l i) (k j)).det * alt x l := by
  classical
  have hA := L1 (S := S) Big (fun α : Fin m → ℕ => (Matrix.of fun i j => M (α i) (k j)).det)
    (fun α σ => by
      have := Matrix.det_permute σ (Matrix.of fun i j => M (α i) (k j))
      rw [← this]; rfl) (fun i a => x i ^ a)
  unfold alt
  rw [← hA]
  have h2 : ∀ α : Fin m → ℕ, algebraMap ℚ S (Matrix.of fun i j => M (α i) (k j)).det * ∏ i, x i ^ α i
     = ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : S) *
        ∏ i, (algebraMap ℚ S (M (α i) (k (σ i))) * x i ^ α i) := by
    intro α
    rw [← Matrix.det_transpose, Matrix.det_apply', map_sum, sum_mul]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply, map_mul, map_intCast, map_prod, prod_mul_distrib]
    ring
  rw [sum_congr rfl fun α _ => h2 α, sum_comm, ← Matrix.det_transpose, Matrix.det_apply']
  refine sum_congr rfl fun σ _ => ?_
  rw [← mul_sum]
  congr 1
  simp only [Matrix.transpose_apply, Matrix.of_apply, hp]
  rw [prod_univ_sum]

theorem GG_perm {A : Type} [CommRing A] (p : ℕ → A) (Q : ℕ) {m n : ℕ} (α : Fin m → ℕ) (β : Fin n → ℕ)
    (π : Equiv.Perm (Fin m)) :
    GG p Q (α ∘ π) β = ((Equiv.Perm.sign π : ℤ) : A) * GG p Q α β := by
  unfold GG
  rw [mul_sum, ← Equiv.sum_comp (Equiv.mulRight π)]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [mul_sum]
  symm
  refine sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl _)) ?_ ?_
  · intro K
    simp only [bx, Fintype.mem_piFinset, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp,
      Equiv.symm_symm, id]
    constructor
    · intro h i j; exact h _ _
    · intro h i j; simpa using h (π.symm i) j
  · intro K _
    have e1 : (∀ i, ∑ j, K i j + (σ i : ℕ) = α i) ↔
        (∀ i, ∑ j, K (π i) j + ((Equiv.mulRight π σ) i : ℕ) = (α ∘ π) i) := by
      constructor
      · intro h i; simpa using h (π i)
      · intro h i; simpa using h (π.symm i)
    have e2 : ∀ j, ∑ i, K (π i) j = ∑ i, K i j := fun j => Equiv.sum_comp π (fun i => K i j)
    have e3 : ∏ i, ∏ j, p (K (π i) j) = ∏ i, ∏ j, p (K i j) :=
      Equiv.prod_comp π (fun i => ∏ j, p (K i j))
    simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp, Equiv.symm_symm, id] at *
    simp only [e2, e3, ← e1]
    rw [mul_ite, mul_zero]
    refine if_congr Iff.rfl ?_ rfl
    have hs : ((Equiv.Perm.sign π : ℤ) : A) * ((Equiv.Perm.sign π : ℤ) : A) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    simp only [Equiv.coe_mulRight, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
    ring

theorem GG_symm {A : Type} [CommRing A] (p : ℕ → A) (Q : ℕ) {m n : ℕ} (α : Fin m → ℕ) (β : Fin n → ℕ) :
    GG p Q α β = GG p Q β α := by
  unfold GG
  rw [sum_comm]
  refine sum_congr rfl fun τ _ => sum_congr rfl fun σ _ => ?_
  refine sum_bij' (fun K _ => fun j i => K i j) (fun K _ => fun j i => K i j) ?_ ?_ ?_ ?_ ?_
  · intro K; simp only [bx, Fintype.mem_piFinset]; exact fun h i j => h j i
  · intro K; simp only [bx, Fintype.mem_piFinset]; exact fun h i j => h j i
  · intros; rfl
  · intros; rfl
  · intro K _
    rw [prod_comm]
    refine if_congr and_comm ?_ rfl
    ring

theorem GG_perm' {A : Type} [CommRing A] (p : ℕ → A) (Q : ℕ) {m n : ℕ} (α : Fin m → ℕ) (β : Fin n → ℕ)
    (π : Equiv.Perm (Fin n)) :
    GG p Q α (β ∘ π) = ((Equiv.Perm.sign π : ℤ) : A) * GG p Q α β := by
  rw [GG_symm, GG_perm, GG_symm]

theorem vand_hom {S : Type} [CommRing S] {m : ℕ} (x : Fin m → S) :
    alt x (fun j => (j : ℕ)) = ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : S) *
      ∏ i, (x i ^ (σ i : ℕ) * (1 - x i) ^ ((σ i).rev : ℕ)) := by
  have h1 : alt x (fun j => (j : ℕ)) = (Matrix.vandermonde x).det := rfl
  have h2 : (Matrix.vandermonde x).det = (Matrix.projVandermonde x (fun i => 1 - x i)).det := by
    rw [Matrix.det_projVandermonde, Matrix.det_vandermonde]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    ring
  rw [h1, h2, ← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem row_eq {S : Type} [CommRing S] {m n : ℕ} (U W : ℕ) (t : S) (K : Fin n → ℕ)
    (hK : ∀ j, K j ≤ W) (s : Fin m) :
    (1 - t) ^ U * (∏ j, (t ^ K j * (1 - t) ^ (W - K j))) * (t ^ (s : ℕ) * (1 - t) ^ (s.rev : ℕ)) =
      phi (U + n * W + (m - 1)) t (∑ j, K j + s) := by
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  have h1 : ∑ j, (W - K j) + ∑ j, K j = n * W := by
    rw [← sum_add_distrib, sum_congr rfl fun j _ => Nat.sub_add_cancel (hK j)]
    simp
  have h2 := s.isLt
  have h3 : U + n * W + (m - 1) - (∑ j, K j + s) = U + ∑ j, (W - K j) + (s.rev : ℕ) := by
    rw [Fin.val_rev]; omega
  unfold phi
  rw [h3, pow_add, pow_add, pow_add]
  ring

theorem bin_exp {S : Type} [CommRing S] [Algebra ℚ S] (a b : S) (W : ℕ) :
    (1 - (a + b)) ^ W = ∑ k ∈ range (W + 1), algebraMap ℚ S (qW W k) *
      ((a ^ k * (1 - a) ^ (W - k)) * (b ^ k * (1 - b) ^ (W - k))) := by
  have : 1 - (a + b) = -(a * b) + (1 - a) * (1 - b) := by ring
  rw [this, add_pow]
  refine sum_congr rfl fun k _ => ?_
  unfold qW
  rw [map_mul, map_pow, map_neg, map_one, map_natCast, neg_pow, mul_pow, mul_pow]
  ring

theorem mem_bx {m n Q : ℕ} {K : Fin m → Fin n → ℕ} : K ∈ bx m n Q ↔ ∀ i j, K i j < Q := by
  simp [bx]

theorem core_left {S : Type} [CommRing S] [Algebra ℚ S] {m n : ℕ} (U V W : ℕ) (x : Fin m → S)
    (y : Fin n → S) :
    ((∏ i, (1 - x i) ^ U) * (∏ j, (1 - y j) ^ V) * ∏ i, ∏ j, (1 - (x i + y j)) ^ W) *
      (alt x (fun j => (j : ℕ)) * alt y (fun j => (j : ℕ))) =
    ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin n), ∑ K ∈ bx m n (W + 1),
      algebraMap ℚ S (((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ) *
        ∏ i, ∏ j, qW W (K i j)) *
        ((∏ i, phi (U + n * W + (m - 1)) (x i) (∑ j, K i j + (σ i : ℕ))) *
         ∏ j, phi (V + m * W + (n - 1)) (y j) (∑ i, K i j + (τ j : ℕ))) := by
  have h1 : ∏ i, ∏ j, (1 - (x i + y j)) ^ W = ∑ K ∈ bx m n (W + 1), ∏ i, ∏ j,
      (algebraMap ℚ S (qW W (K i j)) * ((x i ^ K i j * (1 - x i) ^ (W - K i j)) *
        (y j ^ K i j * (1 - y j) ^ (W - K i j)))) := by
    simp_rw [bin_exp, prod_univ_sum]
    rfl
  rw [vand_hom x, vand_hom y, h1, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun K hK => ?_
  rw [mem_bx] at hK
  rw [prod_congr rfl fun i _ => (row_eq U W (x i) (K i) (fun j => Nat.lt_succ_iff.1 (hK i j)) (σ i)).symm,
    prod_congr rfl fun j _ => (row_eq V W (y j) (fun i => K i j)
      (fun i => Nat.lt_succ_iff.1 (hK i j)) (τ j)).symm]
  simp only [prod_mul_distrib, map_mul, map_intCast, map_prod]
  rw [prod_comm (f := fun i j => y j ^ K i j), prod_comm (f := fun i j => (1 - y j) ^ (W - K i j))]
  ring

theorem core {S : Type} [CommRing S] [Algebra ℚ S] {m n : ℕ} (U V W : ℕ) (x : Fin m → S)
    (y : Fin n → S) (B1 B2 : ℕ) (h1 : U + n * W + m ≤ B1) (h2 : V + m * W + n ≤ B2) :
    ((∏ i, (1 - x i) ^ U) * (∏ j, (1 - y j) ^ V) * ∏ i, ∏ j, (1 - (x i + y j)) ^ W) *
      (alt x (fun j => (j : ℕ)) * alt y (fun j => (j : ℕ))) =
    ∑ k ∈ sm B1 m, ∑ k' ∈ sm B2 n, algebraMap ℚ S (GG (qW W) (W + 1) k k') *
      ((Matrix.of fun i j => phi (U + n * W + (m - 1)) (x i) (k j)).det *
       (Matrix.of fun i j => phi (V + m * W + (n - 1)) (y i) (k' j)).det) := by
  classical
  set f := phi (S := S) (U + n * W + (m - 1)) with hf
  set g := phi (S := S) (V + m * W + (n - 1)) with hg
  have e1 : ∀ k ∈ sm B1 m, ∑ k' ∈ sm B2 n, algebraMap ℚ S (GG (qW W) (W + 1) k k') *
      ((Matrix.of fun i j => f (x i) (k j)).det * (Matrix.of fun i j => g (y i) (k' j)).det) =
      ∑ β ∈ Fintype.piFinset (fun _ : Fin n => range B2),
        (algebraMap ℚ S (GG (qW W) (W + 1) k β) * (Matrix.of fun i j => f (x i) (k j)).det) *
          ∏ j, g (y j) (β j) := by
    intro k _
    have := L1 (S := S) B2 (fun β => GG (qW W) (W + 1) k β) (fun β σ => GG_perm' _ _ _ _ _)
      (fun i a => g (y i) a)
    calc _ = (Matrix.of fun i j => f (x i) (k j)).det * ∑ k' ∈ sm B2 n,
          algebraMap ℚ S (GG (qW W) (W + 1) k k') * (Matrix.of fun i j => g (y i) (k' j)).det := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ => ?_; ring
      _ = _ := by rw [← this, mul_sum]; refine sum_congr rfl fun _ _ => ?_; ring
  rw [sum_congr rfl e1, sum_comm]
  have e2 : ∀ β ∈ Fintype.piFinset (fun _ : Fin n => range B2), ∑ k ∈ sm B1 m,
        (algebraMap ℚ S (GG (qW W) (W + 1) k β) * (Matrix.of fun i j => f (x i) (k j)).det) *
          ∏ j, g (y j) (β j) = ∑ α ∈ Fintype.piFinset (fun _ : Fin m => range B1),
          algebraMap ℚ S (GG (qW W) (W + 1) α β) * ((∏ i, f (x i) (α i)) * ∏ j, g (y j) (β j)) := by
    intro β _
    have := L1 (S := S) B1 (fun α => GG (qW W) (W + 1) α β) (fun β σ => GG_perm _ _ _ _ _)
      (fun i a => f (x i) a)
    rw [← sum_mul, ← this, sum_mul]
    refine sum_congr rfl fun _ _ => ?_
    ring
  rw [sum_congr rfl e2, sum_comm, core_left]
  have e3 : ∀ (α : Fin m → ℕ) (β : Fin n → ℕ), algebraMap ℚ S (GG (qW W) (W + 1) α β) *
      ((∏ i, f (x i) (α i)) * ∏ j, g (y j) (β j)) =
      ∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin n), ∑ K ∈ bx m n (W + 1),
      if (fun i => ∑ j, K i j + (σ i : ℕ)) = α then (if (fun j => ∑ i, K i j + (τ j : ℕ)) = β then
      algebraMap ℚ S (((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ) *
        ∏ i, ∏ j, qW W (K i j)) * ((∏ i, f (x i) (α i)) * ∏ j, g (y j) (β j)) else 0) else 0 := by
    intro α β
    unfold GG
    simp only [map_sum, sum_mul]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => sum_congr rfl fun K _ => ?_
    rw [← ite_and, apply_ite (algebraMap ℚ S), map_zero, ite_mul, zero_mul]
    refine if_congr ?_ rfl rfl
    rw [funext_iff, funext_iff]
  simp_rw [e3]
  symm
  calc _ = ∑ α ∈ Fintype.piFinset (fun _ : Fin m => range B1), ∑ σ : Equiv.Perm (Fin m),
        ∑ τ : Equiv.Perm (Fin n), ∑ K ∈ bx m n (W + 1),
        ∑ β ∈ Fintype.piFinset (fun _ : Fin n => range B2),
      (if (fun i => ∑ j, K i j + (σ i : ℕ)) = α then (if (fun j => ∑ i, K i j + (τ j : ℕ)) = β then
      algebraMap ℚ S (((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ) *
        ∏ i, ∏ j, qW W (K i j)) * ((∏ i, f (x i) (α i)) * ∏ j, g (y j) (β j)) else 0) else 0) := by
        refine sum_congr rfl fun α _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun σ _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun τ _ => ?_
        rw [sum_comm]
    _ = _ := by
        rw [sum_comm]; refine sum_congr rfl fun σ _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun τ _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun K hK => ?_
        rw [mem_bx] at hK
        have hr : ∀ i, ∑ j, K i j ≤ n * W := fun i => by
          calc _ ≤ ∑ j : Fin n, W := sum_le_sum fun j _ => Nat.lt_succ_iff.1 (hK i j)
            _ = _ := by simp
        have hc : ∀ j, ∑ i, K i j ≤ m * W := fun j => by
          calc _ ≤ ∑ i : Fin m, W := sum_le_sum fun i _ => Nat.lt_succ_iff.1 (hK i j)
            _ = _ := by simp
        rw [sum_eq_single (fun i => ∑ j, K i j + (σ i : ℕ)),
          sum_eq_single (fun j => ∑ i, K i j + (τ j : ℕ))]
        · exact (if_pos rfl).trans (if_pos rfl)
        · intro b _ hb; rw [if_pos rfl, if_neg (Ne.symm hb)]
        · intro h; exfalso; apply h
          simp only [Fintype.mem_piFinset, mem_range]
          intro j; have := hc j; have := (τ j).isLt; omega
        · intro b _ hb; refine sum_eq_zero fun _ _ => ?_; rw [if_neg (Ne.symm hb)]
        · intro h; exfalso; apply h
          simp only [Fintype.mem_piFinset, mem_range]
          intro i; have := hr i; have := (σ i).isLt; omega

section JT
variable {R : Type} [CommRing R] [Algebra ℚ R]

noncomputable def hh {m : ℕ} (x : Fin m → R) (r : ℕ) : R := MvPolynomial.aeval x (MvPolynomial.hsymm (Fin m) ℚ r)

theorem hh_eq {m : ℕ} (x : Fin m → R) (r : ℕ) : hh x r = ∑ κ ∈ piAntidiag (univ : Finset (Fin m)) r, ∏ i, x i ^ κ i := by
  classical
  unfold hh MvPolynomial.hsymm
  rw [map_sum]
  refine sum_bij' (fun s _ => fun i => (s : Multiset (Fin m)).count i)
    (fun κ hκ => ⟨∑ i, Multiset.replicate (κ i) i, by
      simp only [mem_piAntidiag] at hκ; simp [Multiset.card_sum, hκ.1]⟩) ?_ ?_ ?_ ?_ ?_
  · intro s _
    simp only [mem_piAntidiag, mem_univ, implies_true, and_true]
    rw [Multiset.sum_count_eq_card (by simp)]
    exact s.2
  · intros; exact mem_univ _
  · intro s _
    apply Subtype.ext
    ext a
    simp [Multiset.count_sum', Multiset.count_replicate]
  · intro κ hκ
    funext a
    simp [Multiset.count_sum', Multiset.count_replicate]
  · intro s _
    rw [map_multiset_prod, Multiset.map_map]
    rw [Finset.prod_multiset_map_count]
    simp only [Function.comp, MvPolynomial.aeval_X]
    refine prod_subset (subset_univ _) ?_
    intro i _ hi
    rw [Multiset.count_eq_zero_of_notMem (by simpa using hi)]; simp

theorem geo_mul (a : R) : PowerSeries.mk (fun k => a ^ k) * (1 - PowerSeries.C a * PowerSeries.X) = 1 := by
  ext k
  rw [mul_sub, mul_one, map_sub, ← mul_assoc]
  cases k with
  | zero => simp
  | succ k =>
    rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k)]
    ring

theorem H_eq {m : ℕ} (x : Fin m → R) : PowerSeries.mk (hh x) = ∏ i, PowerSeries.mk (fun k => x i ^ k) := by
  classical
  ext r
  rw [PowerSeries.coeff_mk, hh_eq, PowerSeries.coeff_prod]
  refine sum_bij' (fun κ _ => Finsupp.equivFunOnFinite.symm κ) (fun κ _ => ⇑κ) ?_ ?_ ?_ ?_ ?_
  · intro κ h
    simp only [mem_piAntidiag] at h
    simp [mem_finsuppAntidiag, h.1]
  · intro κ h
    simp only [mem_finsuppAntidiag] at h
    simp [h.1]
  · intros; rfl
  · intros; ext; rfl
  · intro κ _; simp

noncomputable def PP {m : ℕ} (x : Fin m → R) (s : Finset (Fin m)) : Polynomial R :=
  ∏ i ∈ s, (1 - Polynomial.C (x i) * Polynomial.X)

theorem PP_deg {m : ℕ} (x : Fin m → R) (s : Finset (Fin m)) : (PP x s).natDegree ≤ s.card := by
  unfold PP
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc _ ≤ ∑ i ∈ s, 1 := sum_le_sum fun i _ => by compute_degree
    _ = _ := by simp

theorem PP_coe {m : ℕ} (x : Fin m → R) (s : Finset (Fin m)) :
    (PP x s : PowerSeries R) = ∏ i ∈ s, (1 - PowerSeries.C (x i) * PowerSeries.X) := by
  unfold PP
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine prod_congr rfl fun i _ => ?_
  simp

theorem conv (h : ℕ → R) (P : Polynomial R) (M a : ℕ) (hP : P.natDegree < M) :
    PowerSeries.coeff a (PowerSeries.mk h * (P : PowerSeries R)) =
      ∑ j : Fin M, (if (j : ℕ) ≤ a then h (a - j) else 0) * P.coeff j := by
  rw [PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Prod.swap, PowerSeries.coeff_mk, Polynomial.coeff_coe]
  rw [Fin.sum_univ_eq_sum_range (fun j => (if (j : ℕ) ≤ a then h (a - j) else 0) * P.coeff j)]
  have e1 : ∑ j ∈ range (a + 1), h (a - j) * P.coeff j =
      ∑ j ∈ range (a + 1 + M), (if (j : ℕ) ≤ a then h (a - j) else 0) * P.coeff j := by
    rw [sum_congr rfl (g := fun j => (if (j : ℕ) ≤ a then h (a - j) else 0) * P.coeff j)
      (fun j hj => by rw [if_pos (by simpa [Nat.lt_succ_iff] using hj)])]
    refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
    rw [if_neg (by simpa [Nat.lt_succ_iff] using hj), zero_mul]
  rw [e1]
  symm
  refine sum_subset (range_mono (by omega)) fun j _ hj => ?_
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hj; omega), mul_zero]

theorem pow_exp {m : ℕ} (x : Fin m → R) (k : Fin m) (a : ℕ) :
    x k ^ a = ∑ j : Fin m, (if (j : ℕ) ≤ a then hh x (a - j) else 0) * (PP x (univ.erase k)).coeff j := by
  rw [← conv]
  · rw [H_eq, PP_coe, ← mul_prod_erase univ _ (mem_univ k), mul_assoc, ← prod_mul_distrib,
      prod_congr rfl fun i _ => geo_mul (x i)]
    simp
  · refine lt_of_le_of_lt (PP_deg _ _) ?_
    rw [card_erase_of_mem (mem_univ k)]
    have := k.isLt
    simp; omega

theorem hh_zero {m : ℕ} (x : Fin m → R) : hh x 0 = 1 := by simp [hh]

theorem alt_eq {m : ℕ} (x : Fin m → R) (l : Fin m → ℕ) :
    alt x l = (Matrix.of fun i j : Fin m => if (j : ℕ) ≤ l i then hh x (l i - j) else 0).det *
      alt x (fun j => (j : ℕ)) := by
  have key : ∀ l : Fin m → ℕ, alt x l = (Matrix.of fun i j : Fin m => if (j : ℕ) ≤ l i then hh x (l i - j) else 0).det *
      (Matrix.of fun i j : Fin m => (PP x (univ.erase i)).coeff j).det := by
    intro l
    unfold alt
    rw [← Matrix.det_transpose, ← Matrix.det_transpose (Matrix.of fun i j : Fin m => (PP x (univ.erase i)).coeff j),
      ← Matrix.det_mul]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply]
    exact pow_exp x j (l i)
  rw [key l, key (fun j => (j : ℕ))]
  have : (Matrix.of fun i j : Fin m => if (j : ℕ) ≤ (i : ℕ) then hh x ((i : ℕ) - j) else 0).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [hh_zero]
    · intro i j hij
      simp only [Matrix.of_apply]
      rw [if_neg]
      have : i < j := hij
      simpa using this
  rw [this, one_mul]

noncomputable def JT {m : ℕ} (x : Fin m → R) (lam : YoungDiagram) (M : ℕ) : R := 
  (Matrix.of fun i j : Fin M => if (i : ℕ) ≤ lam.rowLen i + j then hh x (lam.rowLen i + j - i) else 0).det

theorem rowLen_zero {lam : YoungDiagram} {i : ℕ} (h : lam.colLen 0 ≤ i) : lam.rowLen i = 0 := by
  by_contra h0
  have : (i, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h0)
  have := YoungDiagram.mem_iff_lt_colLen.1 this
  omega

theorem rowLen_pos {lam : YoungDiagram} {i : ℕ} (h : i < lam.colLen 0) : 0 < lam.rowLen i :=
  YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.mem_iff_lt_colLen.2 h)

theorem JT_succ {m : ℕ} (x : Fin m → R) (lam : YoungDiagram) (M : ℕ) (h : lam.colLen 0 ≤ M) :
    JT x lam (M + 1) = JT x lam M := by
  unfold JT
  rw [Matrix.det_succ_row _ (Fin.last M), sum_eq_single (Fin.last M)]
  · simp only [Matrix.of_apply, Fin.val_last, rowLen_zero h, zero_add, le_refl, if_true, Nat.sub_self, hh_zero,
      Fin.succAbove_last]
    rw [← two_mul, pow_mul]
    simp only [even_two, Even.neg_pow, one_pow, one_mul]
    rfl
  · intro j _ hj
    have : ¬ (M ≤ (j : ℕ)) := by
      intro h1; apply hj; ext; simp; omega
    simp [rowLen_zero h, this]
  · simp

theorem JT_stab {m : ℕ} (x : Fin m → R) (lam : YoungDiagram) (M : ℕ) (h : lam.colLen 0 ≤ M) :
    JT x lam M = schur x lam := by
  induction M, h using Nat.le_induction with
  | base => rfl
  | succ M h ih => rw [JT_succ x lam M h, ih]

theorem alt_LL {m : ℕ} (x : Fin m → R) (lam : YoungDiagram) (h : lam.colLen 0 ≤ m) :
    alt x (LL m lam) = schur x lam * alt x (fun j => (j : ℕ)) := by
  rw [alt_eq, ← JT_stab x lam m h]
  congr 1
  unfold JT
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
  congr 1
  ext i j
  have hi := i.isLt
  have hj := j.isLt
  have e1 : LL m lam i.rev = lam.rowLen i + (m - 1 - i) := by
    unfold LL; rw [Fin.rev_rev, Fin.val_rev]; omega
  have e2 : (j.rev : ℕ) = m - 1 - j := by rw [Fin.val_rev]; omega
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply]
  by_cases h1 : (i : ℕ) ≤ lam.rowLen i + j
  · rw [if_pos h1, if_pos (by rw [e1, e2]; omega), e1, e2]; congr 1; omega
  · rw [if_neg h1, if_neg (by rw [e1, e2]; omega)]

theorem schur_vanish [IsDomain R] {m : ℕ} (x : Fin m → R) (lam : YoungDiagram) (h : m < lam.colLen 0) :
    schur x lam = 0 := by
  rw [← JT_stab x lam _ le_rfl]
  unfold JT
  set M := lam.colLen 0 with hM
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun s => (PP x univ).coeff (Fin.rev s), ?_, ?_⟩
  · intro h0
    have h1 := congrFun h0 (Fin.rev ⟨0, by omega⟩)
    simp only [Fin.rev_rev, Pi.zero_apply] at h1
    have h2 : (PP x univ).coeff 0 = 1 := by
      unfold PP; rw [Polynomial.coeff_zero_prod]; simp
    rw [h2] at h1
    exact one_ne_zero h1
  · funext i
    have hi := i.isLt
    have hp := rowLen_pos (lam := lam) (i := i) hi
    have h1 := conv (hh x) (PP x univ) M (lam.rowLen i + (M - 1 - i)) (lt_of_le_of_lt (PP_deg _ _) (by simpa using h))
    rw [H_eq, PP_coe, ← prod_mul_distrib, prod_congr rfl fun i _ => geo_mul (x i)] at h1
    simp only [prod_const_one, PowerSeries.coeff_one] at h1
    rw [if_neg (by omega)] at h1
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    refine Eq.trans ?_ h1.symm
    rw [← Equiv.sum_comp Fin.revPerm]
    refine sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    simp only [Fin.revPerm_apply, Fin.rev_rev]
    congr 1
    rw [Fin.val_rev]
    by_cases h1 : (j : ℕ) ≤ lam.rowLen i + (M - 1 - i)
    · rw [if_pos h1, if_pos (by omega)]; congr 1; omega
    · rw [if_neg h1, if_neg (by omega)]
end JT

theorem GG_mono {A : Type} [CommRing A] (p : ℕ → A) {Q Q' : ℕ} (hQ : Q ≤ Q') {m n : ℕ} (α : Fin m → ℕ)
    (β : Fin n → ℕ) (h : ∀ K : Fin m → Fin n → ℕ, K ∉ bx m n Q → (∀ i, ∑ j, K i j ≤ α i) → ∏ i, ∏ j, p (K i j) = 0) :
    GG p Q α β = GG p Q' α β := by
  unfold GG
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  refine sum_subset ?_ ?_
  · intro K; simp only [mem_bx]; exact fun h i j => lt_of_lt_of_le (h i j) hQ
  · intro K _ hK
    split_ifs with hc
    · rw [h K hK (fun i => by have := hc.1 i; omega), mul_zero]
    · rfl

theorem GG_box {A : Type} [CommRing A] (p : ℕ → A) {Q Q' : ℕ} (hQ : Q ≤ Q') {m n : ℕ} (α : Fin m → ℕ)
    (β : Fin n → ℕ) (h : ∀ i, α i < Q) : GG p Q α β = GG p Q' α β := by
  refine GG_mono p hQ α β fun K hK hr => ?_
  exfalso; apply hK; rw [mem_bx]
  intro i j
  have h3 : K i j ≤ ∑ j, K i j := single_le_sum (f := fun j => K i j) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have := hr i; have := h i; omega

theorem GG_W {m n : ℕ} (W Q : ℕ) (α : Fin m → ℕ) (β : Fin n → ℕ) (h : ∀ i, α i < Q) :
    GG (qW W) (W + 1) α β = GG (qW W) Q α β := by
  rw [GG_box (qW W) (le_max_left Q (W + 1)) α β h]
  refine GG_mono _ (le_max_right _ _) α β fun K hK _ => ?_
  rw [mem_bx] at hK
  push Not at hK
  obtain ⟨i, j, hij⟩ := hK
  refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
  unfold qW
  rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem GG_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (p : ℕ → A) (Q : ℕ) {m n : ℕ}
    (α : Fin m → ℕ) (β : Fin n → ℕ) : φ (GG p Q α β) = GG (fun k => φ (p k)) Q α β := by
  unfold GG
  simp only [map_sum]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => sum_congr rfl fun K _ => ?_
  rw [apply_ite φ, map_zero]
  simp [map_prod]

theorem pw_eval (W k : ℕ) : (pw k).eval (-(W : ℚ)) = qW W k := by
  unfold pw qW
  rw [Polynomial.eval_mul, Polynomial.eval_C, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  have : (k.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem qW_zero_sum {m n Q : ℕ} {A : Type} [CommRing A] (p : ℕ → A) (α : Fin m → ℕ) (β : Fin n → ℕ)
    (h : ∑ i, α i + ∑ j : Fin n, (j : ℕ) ≠ ∑ j, β j + ∑ i : Fin m, (i : ℕ)) : GG p Q α β = 0 := by
  unfold GG
  refine sum_eq_zero fun σ _ => sum_eq_zero fun τ _ => sum_eq_zero fun K _ => ?_
  rw [if_neg]
  rintro ⟨h1, h2⟩
  apply h
  rw [← sum_congr rfl fun i _ => h1 i, ← sum_congr rfl fun i _ => h2 i, sum_add_distrib, sum_add_distrib,
    Equiv.sum_comp σ (fun i => (i : ℕ)), Equiv.sum_comp τ (fun i => (i : ℕ)), sum_comm]
  ring

theorem GG_stab {A : Type} [CommRing A] (p : ℕ → A) (hp : p 0 = 1) (Q : ℕ) (hQ : 0 < Q) {m n : ℕ}
    (α : Fin m → ℕ) (β : Fin n → ℕ) :
    GG p Q (Fin.cons 0 (fun i => α i + 1) : Fin (m + 1) → ℕ) β = GG p Q α β := by
  classical
  unfold GG
  symm
  have key : ∀ (f : Equiv.Perm (Fin (m + 1)) → A), (∀ a : Fin m, ∀ e, f (Equiv.Perm.decomposeFin.symm (a.succ, e)) = 0) →
      ∑ σ, f σ = ∑ e : Equiv.Perm (Fin m), f (Equiv.Perm.decomposeFin.symm (0, e)) := by
    intro f hf
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
    rw [sum_eq_zero (s := (univ : Finset (Fin m))) fun a _ => sum_eq_zero fun e _ => hf a e, add_zero]
  rw [key]
  · refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
    refine sum_of_injOn (fun K => (Fin.cons (fun _ => 0) K : Fin (m + 1) → Fin n → ℕ)) ?_ ?_ ?_ ?_
    · intro K _ K' _ h
      exact (Fin.cons_injective2 h).2
    · intro K hK
      simp only [mem_coe, mem_bx] at hK ⊢
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hQ
      · simpa using hK i j
    · intro K hK hn
      rw [if_neg]
      rintro ⟨h1, h2⟩
      apply hn
      refine ⟨Fin.tail K, ?_, ?_⟩
      · simp only [mem_coe, mem_bx] at hK ⊢
        exact fun i j => hK i.succ j
      · have h0 := h1 0
        simp only [Fin.cons_zero, Nat.add_eq_zero_iff, sum_eq_zero_iff, mem_univ, true_implies] at h0
        have h5 : (fun _ => 0) = K 0 := by funext j; exact (h0.1 j).symm
        change (Fin.cons (fun _ => 0) (Fin.tail K) : Fin (m + 1) → Fin n → ℕ) = K
        rw [h5, Fin.cons_self_tail]
    · intro K _
      refine if_congr ?_ ?_ rfl
      · refine and_congr ?_ ?_
        · rw [Fin.forall_fin_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, sum_const_zero, zero_add,
            Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
            Equiv.refl_apply, Fin.val_succ, Fin.val_zero, true_and]
          refine forall_congr' fun i => ?_
          omega
        · refine forall_congr' fun j => ?_
          rw [Fin.sum_univ_succ]; simp
      · rw [Fin.prod_univ_succ]
        simp [hp]
  · intro a e
    refine sum_eq_zero fun τ _ => sum_eq_zero fun K _ => ?_
    rw [if_neg]
    rintro ⟨h1, _⟩
    have := h1 0
    simp [Equiv.Perm.decomposeFin_symm_apply_zero] at this

theorem pw_ne (k : ℕ) : pw k ≠ 0 := by
  unfold pw
  refine mul_ne_zero ?_ (monic_ascPochhammer ℚ k).ne_zero
  rw [Ne, Polynomial.C_eq_zero]; positivity

theorem pw_deg (k : ℕ) : (pw k).natDegree = k := by
  unfold pw
  rw [Polynomial.natDegree_C_mul (by positivity), ascPochhammer_natDegree]

theorem pw_lead (k : ℕ) : (pw k).leadingCoeff = 1 / (k.factorial : ℚ) := by
  unfold pw
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, (monic_ascPochhammer ℚ k).leadingCoeff, mul_one]

theorem GG_deg {m n : ℕ} (Q s : ℕ) (α : Fin m → ℕ) (β : Fin n → ℕ) (h : ∑ i, α i = s + ∑ i : Fin m, (i : ℕ)) :
    (GG pw Q α β).natDegree ≤ s ∧ (GG pw Q α β).coeff s = GG (fun k => 1 / (k.factorial : ℚ)) Q α β := by
  have key : ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) (K : Fin m → Fin n → ℕ),
    let T := (if (∀ i, ∑ j, K i j + (σ i : ℕ) = α i) ∧ (∀ j, ∑ i, K i j + (τ j : ℕ) = β j) then
      ((Equiv.Perm.sign σ : ℤ) : Polynomial ℚ) * ((Equiv.Perm.sign τ : ℤ) : Polynomial ℚ) * ∏ i, ∏ j, pw (K i j) else 0)
    T.natDegree ≤ s ∧ T.coeff s = (if (∀ i, ∑ j, K i j + (σ i : ℕ) = α i) ∧ (∀ j, ∑ i, K i j + (τ j : ℕ) = β j) then
      ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ) * ∏ i, ∏ j, 1 / ((K i j).factorial : ℚ) else 0) := by
    intro σ τ K
    dsimp only
    split_ifs with hc
    · have hs : ∑ i, ∑ j, K i j = s := by
        rw [← sum_congr rfl fun i _ => hc.1 i, sum_add_distrib, Equiv.sum_comp σ (fun i => (i : ℕ))] at h
        omega
      have hd : (∏ i, ∏ j, pw (K i j)).natDegree = s := by
        rw [Polynomial.natDegree_prod _ _ fun i _ => prod_ne_zero_iff.2 fun j _ => pw_ne _, ← hs]
        refine sum_congr rfl fun i _ => ?_
        rw [Polynomial.natDegree_prod _ _ fun j _ => pw_ne _]
        exact sum_congr rfl fun j _ => pw_deg _
      have hl : (∏ i, ∏ j, pw (K i j)).coeff s = ∏ i, ∏ j, 1 / ((K i j).factorial : ℚ) := by
        rw [← hd, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_prod]
        refine prod_congr rfl fun i _ => ?_
        rw [Polynomial.leadingCoeff_prod]
        exact prod_congr rfl fun j _ => pw_lead _
      have hC : ((Equiv.Perm.sign σ : ℤ) : Polynomial ℚ) * ((Equiv.Perm.sign τ : ℤ) : Polynomial ℚ) =
        Polynomial.C (((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ)) := by simp
      rw [hC]
      refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans hd.le, ?_⟩
      rw [Polynomial.coeff_C_mul, hl]
    · simp
  unfold GG
  constructor
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ => Polynomial.natDegree_sum_le_of_forall_le _ _ fun τ _ =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun K _ => (key σ τ K).1
  · simp only [Polynomial.finsetSum_coeff]
    exact sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => sum_congr rfl fun K _ => (key σ τ K).2

theorem multi_eq {n : ℕ} (κ : Fin n → ℕ) : ((Nat.multinomial univ κ : ℕ) : ℚ) =
    ((∑ j, κ j).factorial : ℚ) * ∏ j, 1 / ((κ j).factorial : ℚ) := by
  have h := Nat.multinomial_spec univ κ
  have h2 : (∏ j, ((κ j).factorial : ℚ)) * (Nat.multinomial univ κ : ℕ) = ((∑ j, κ j).factorial : ℚ) := by
    exact_mod_cast h
  have h3 : (∏ j, ((κ j).factorial : ℚ)) ≠ 0 := prod_ne_zero_iff.2 fun j _ => by positivity
  rw [← h2]
  simp only [one_div, prod_inv_distrib]
  field_simp

theorem contingency {m n : ℕ} (r : Fin m → ℕ) (c : Fin n → ℕ) (h : ∑ i, r i = ∑ j, c j) (Q : ℕ)
    (hQ : ∀ i, r i < Q) :
    (∑ K ∈ bx m n Q, if (∀ i, ∑ j, K i j = r i) ∧ (∀ j, ∑ i, K i j = c j) then
      ∏ i, ∏ j, 1 / ((K i j).factorial : ℚ) else 0) =
    ((∑ j, c j).factorial : ℚ) * (∏ i, 1 / ((r i).factorial : ℚ)) * ∏ j, 1 / ((c j).factorial : ℚ) := by
  classical
  let Y : Fin n → MvPolynomial (Fin n) ℚ := MvPolynomial.X
  have hmon : ∀ κ : Fin n → ℕ, ∏ j, Y j ^ κ j = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm κ) (1 : ℚ) := by
    intro κ
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
    simp [Y]
  have hco : ∀ κ : Fin n → ℕ, MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm c) (∏ j, Y j ^ κ j) =
      if κ = c then (1 : ℚ) else 0 := by
    intro κ
    rw [hmon, MvPolynomial.coeff_monomial]
    refine if_congr ?_ rfl rfl
    exact Finsupp.equivFunOnFinite.symm.injective.eq_iff
  have hpow : ∀ s : ℕ, (∑ j, Y j) ^ s = ∑ κ ∈ piAntidiag univ s, MvPolynomial.C ((Nat.multinomial univ κ : ℕ) : ℚ) * ∏ j, Y j ^ κ j := by
    intro s
    rw [sum_pow_eq_sum_piAntidiag]
    refine sum_congr rfl fun κ _ => ?_
    simp
  have e1 : (∑ j, Y j) ^ (∑ i, r i) = ∑ K ∈ Fintype.piFinset (fun i => piAntidiag (univ : Finset (Fin n)) (r i)),
      MvPolynomial.C (∏ i, ((Nat.multinomial univ (K i) : ℕ) : ℚ)) * ∏ j, Y j ^ (∑ i, K i j) := by
    rw [← prod_pow_eq_pow_sum]
    simp_rw [hpow]
    rw [prod_univ_sum]
    refine sum_congr rfl fun K _ => ?_
    rw [prod_mul_distrib, map_prod, prod_comm]
    congr 1
    exact prod_congr rfl fun j _ => prod_pow_eq_pow_sum _ _ _
  have e2 := hpow (∑ i, r i)
  rw [e1] at e2
  have e3 := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm c)) e2
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, hco, mul_ite, mul_one, mul_zero] at e3
  rw [sum_ite_eq' (piAntidiag univ (∑ i, r i)) c, if_pos (by simp [h]), multi_eq] at e3
  have hr : (∏ i, 1 / ((r i).factorial : ℚ)) * ∏ i, ((r i).factorial : ℚ) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    have : ((r i).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  calc _ = (∏ i, 1 / ((r i).factorial : ℚ)) * ∑ K ∈ Fintype.piFinset (fun i => piAntidiag (univ : Finset (Fin n)) (r i)),
        (if (fun j => ∑ i, K i j) = c then ∏ i, ((Nat.multinomial univ (K i) : ℕ) : ℚ) else 0) := by
        rw [mul_sum]
        symm
        refine sum_subset_zero_on_sdiff ?_ ?_ ?_
        · intro K hK
          simp only [Fintype.mem_piFinset, mem_piAntidiag] at hK
          rw [mem_bx]
          intro i j
          have h3 : K i j ≤ ∑ j, K i j := single_le_sum (f := fun j => K i j) (fun _ _ => Nat.zero_le _) (mem_univ j)
          have h4 : ∑ j, K i j = r i := (hK i).1
          have := hQ i; omega
        · intro K hK
          rw [if_neg]
          rintro ⟨h1, _⟩
          rw [mem_sdiff] at hK
          apply hK.2
          simp only [Fintype.mem_piFinset, mem_piAntidiag]
          exact fun i => ⟨h1 i, fun _ _ => mem_univ _⟩
        · intro K hK
          simp only [Fintype.mem_piFinset, mem_piAntidiag] at hK
          have h1 : ∀ i, ∑ j, K i j = r i := fun i => (hK i).1
          rw [mul_ite, mul_zero]
          refine if_congr (by rw [funext_iff]; exact ⟨fun h => ⟨h1, h⟩, fun h => h.2⟩) ?_ rfl
          rw [prod_congr rfl fun i _ => multi_eq (K i), prod_mul_distrib, ← mul_assoc]
          simp only [h1]
          rw [hr, one_mul]
    _ = _ := by rw [e3]; ring

theorem GG_lead {m n : ℕ} (Q s : ℕ) (α : Fin m → ℕ) (β : Fin n → ℕ) (hα : ∑ i, α i = s + ∑ i : Fin m, (i : ℕ))
    (hβ : ∑ i, β i = s + ∑ i : Fin n, (i : ℕ)) (hQ : ∀ i, α i < Q) :
    GG (fun k => 1 / (k.factorial : ℚ)) Q α β = (s.factorial : ℚ) *
      (Matrix.of fun i j : Fin m => ee (α i) (j : ℕ)).det * (Matrix.of fun i j : Fin n => ee (β i) (j : ℕ)).det := by
  have key : ∀ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
    (∑ K ∈ bx m n Q, if (∀ i, ∑ j, K i j + (σ i : ℕ) = α i) ∧ (∀ j, ∑ i, K i j + (τ j : ℕ) = β j) then
      ∏ i, ∏ j, 1 / ((K i j).factorial : ℚ) else 0) = (s.factorial : ℚ) * (∏ i, ee (α i) (σ i : ℕ)) *
      ∏ j, ee (β j) (τ j : ℕ) := by
    intro σ τ
    by_cases h1 : ∀ i, (σ i : ℕ) ≤ α i
    · by_cases h2 : ∀ j, (τ j : ℕ) ≤ β j
      · have a1 : ∑ i, (α i - (σ i : ℕ)) = s := by
          have : ∑ i, (α i - (σ i : ℕ)) + ∑ i, (σ i : ℕ) = ∑ i, α i := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => Nat.sub_add_cancel (h1 i)
          rw [Equiv.sum_comp σ (fun i => (i : ℕ))] at this; omega
        have a2 : ∑ i, (β i - (τ i : ℕ)) = s := by
          have : ∑ i, (β i - (τ i : ℕ)) + ∑ i, (τ i : ℕ) = ∑ i, β i := by
            rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => Nat.sub_add_cancel (h2 i)
          rw [Equiv.sum_comp τ (fun i => (i : ℕ))] at this; omega
        have := contingency (fun i => α i - (σ i : ℕ)) (fun j => β j - (τ j : ℕ)) (by rw [a1, a2]) Q
          (fun i => lt_of_le_of_lt (Nat.sub_le _ _) (hQ i))
        rw [a2] at this
        rw [prod_congr rfl (g := fun i => 1 / ((α i - (σ i : ℕ)).factorial : ℚ)) fun i _ => by rw [ee, if_pos (h1 i)],
          prod_congr rfl (g := fun i => 1 / ((β i - (τ i : ℕ)).factorial : ℚ)) fun i _ => by rw [ee, if_pos (h2 i)], ← this]
        refine sum_congr rfl fun K _ => if_congr (and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)) rfl rfl
        · have := h1 i; omega
        · have := h2 j; omega
      · push Not at h2
        obtain ⟨j, hj⟩ := h2
        rw [prod_eq_zero (s := univ) (f := fun j => ee (β j) (τ j : ℕ)) (mem_univ j) (by rw [ee, if_neg (by omega)]), mul_zero]
        refine sum_eq_zero fun K _ => if_neg ?_
        rintro ⟨_, h⟩; have := h j; omega
    · push Not at h1
      obtain ⟨j, hj⟩ := h1
      rw [prod_eq_zero (s := univ) (f := fun j => ee (α j) (σ j : ℕ)) (mem_univ j) (by rw [ee, if_neg (by omega)]), mul_zero, zero_mul]
      refine sum_eq_zero fun K _ => if_neg ?_
      rintro ⟨h, _⟩; have := h j; omega
  unfold GG
  rw [← Matrix.det_transpose, Matrix.det_apply', ← Matrix.det_transpose (Matrix.of fun i j : Fin n => ee (β i) (j : ℕ)),
    Matrix.det_apply', mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun τ _ => ?_
  have := key σ τ
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  calc _ = ((Equiv.Perm.sign σ : ℤ) : ℚ) * ((Equiv.Perm.sign τ : ℤ) : ℚ) * (∑ K ∈ bx m n Q, if (∀ i, ∑ j, K i j + (σ i : ℕ) = α i) ∧ (∀ j, ∑ i, K i j + (τ j : ℕ) = β j) then
      ∏ i, ∏ j, 1 / ((K i j).factorial : ℚ) else 0) := by
        rw [mul_sum]; refine sum_congr rfl fun K _ => ?_; rw [mul_ite, mul_zero]
    _ = _ := by rw [this]; ring

theorem ee_det {m : ℕ} (k : Fin m → ℕ) (hk : StrictMono k) :
    (Matrix.of fun i j : Fin m => ee (k i) (j : ℕ)).det ≠ 0 := by
  have h1 : (Matrix.of fun i j : Fin m => ee (k i) (j : ℕ)) =
      Matrix.of fun i j : Fin m => (1 / ((k i).factorial : ℚ)) *
        (Matrix.of (fun i j : Fin m => ((descPochhammer ℚ (j : ℕ)).eval ((k i : ℕ) : ℚ)))) i j := by
    ext i j
    simp only [Matrix.of_apply, descPochhammer_eval_eq_descFactorial]
    unfold ee
    have : ((k i).factorial : ℚ) ≠ 0 := by positivity
    split_ifs with h
    · have h2 := Nat.factorial_mul_descFactorial h
      have h3 : (((k i - (j : ℕ)).factorial : ℕ) : ℚ) * (((k i).descFactorial (j : ℕ) : ℕ) : ℚ) = ((k i).factorial : ℚ) := by exact_mod_cast h2
      have h4 : (((k i - (j : ℕ)).factorial : ℕ) : ℚ) ≠ 0 := by positivity
      field_simp
      linarith
    · rw [Nat.descFactorial_of_lt (by omega)]; simp
  rw [h1, Matrix.det_mul_column]
  refine mul_ne_zero (prod_ne_zero_iff.2 fun i _ => by positivity) ?_
  rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => ((k i : ℕ) : ℚ)) (fun j => descPochhammer ℚ (j : ℕ))
    (fun i => descPochhammer_natDegree ℚ _) (fun i => monic_descPochhammer ℚ _), Matrix.det_vandermonde_ne_zero_iff]
  exact Nat.cast_injective.comp hk.injective

theorem mem_diag {S : Finset (ℕ × ℕ)} {lam : YoungDiagram} : lam ∈ diagramsIn S ↔ lam.cells ⊆ S := by
  unfold diagramsIn
  simp only [mem_map, mem_subtype, mem_powerset]
  constructor
  · rintro ⟨s, hs, rfl⟩; exact hs
  · intro h; exact ⟨⟨lam.cells, lam.isLowerSet⟩, h, rfl⟩

theorem colLen_le_of {lam : YoungDiagram} {m : ℕ} (h : ∀ c ∈ lam.cells, c.1 < m) : lam.colLen 0 ≤ m := by
  by_contra h0
  have h1 : (m, 0) ∈ lam := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
  have := h _ ((YoungDiagram.mem_cells _).2 h1)
  simp at this

theorem fst_lt {lam : YoungDiagram} {m : ℕ} (h : lam.colLen 0 ≤ m) {c : ℕ × ℕ} (hc : c ∈ lam.cells) : c.1 < m := by
  have h1 : (c.1, c.2) ∈ lam := (YoungDiagram.mem_cells _).1 hc
  have h2 := YoungDiagram.mem_iff_lt_colLen.1 (lam.up_left_mem le_rfl (Nat.zero_le _) h1)
  omega

theorem colLen_mono {lam nu : YoungDiagram} (h : nu ≤ lam) : nu.colLen 0 ≤ lam.colLen 0 :=
  colLen_le_of fun _ hc => fst_lt le_rfl (YoungDiagram.cells_subset_iff.2 h hc)

theorem LL_mono (m : ℕ) (lam : YoungDiagram) : StrictMono (LL m lam) := by
  intro i j hij
  unfold LL
  have h1 := lam.rowLen_anti (Fin.rev j) (Fin.rev i) (Fin.rev_le_rev.2 hij.le)
  have h2 : (i : ℕ) < j := hij
  omega

theorem prod_cells {R : Type} [CommRing R] (lam nu : YoungDiagram) (m : ℕ) (h : lam.colLen 0 ≤ m) (g : ℕ × ℕ → R) :
    ∏ c ∈ lam.cells \ nu.cells, g c = ∏ i ∈ range m, ∏ j ∈ Ico (nu.rowLen i) (lam.rowLen i), g (i, j) := by
  refine prod_finset_product _ _ _ ?_
  rintro ⟨i, j⟩
  simp only [mem_sdiff, mem_range, mem_Ico]
  have h1 : (i, j) ∈ lam.cells ↔ j < lam.rowLen i := by rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  have h2 : (i, j) ∈ nu.cells ↔ j < nu.rowLen i := by rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨fst_lt h a, ?_, h1.1 a⟩
    rw [h2] at b; omega
  · rintro ⟨_, a, b⟩
    refine ⟨h1.2 b, ?_⟩
    rw [h2]; omega

theorem card_eq (lam : YoungDiagram) (m : ℕ) (h : lam.colLen 0 ≤ m) : lam.card = ∑ i ∈ range m, lam.rowLen i := by
  have h0 : lam.card = ∑ c ∈ lam.cells, 1 := by simp [YoungDiagram.card]
  rw [h0, sum_finset_product lam.cells (range m) (fun i => range (lam.rowLen i))]
  · simp
  · rintro ⟨i, j⟩
    have h1 : (i, j) ∈ lam.cells ↔ j < lam.rowLen i := by rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen]
    simp only [mem_range]
    exact ⟨fun a => ⟨fst_lt h a, h1.1 a⟩, fun a => h1.2 a.2⟩

theorem LL_sum (lam : YoungDiagram) (m : ℕ) (h : lam.colLen 0 ≤ m) :
    ∑ i, LL m lam i = lam.card + ∑ i : Fin m, (i : ℕ) := by
  unfold LL
  rw [sum_add_distrib, card_eq lam m h, ← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp Fin.revPerm (fun i : Fin m => lam.rowLen i)]
  rfl

theorem rowLen_le_card (lam : YoungDiagram) (i : ℕ) : lam.rowLen i ≤ lam.card := by
  rw [YoungDiagram.rowLen_eq_card]; exact card_le_card (filter_subset _ _)

theorem LL_lt (lam : YoungDiagram) (m : ℕ) (i : Fin m) : LL m lam i < lam.card + m := by
  have := rowLen_le_card lam (Fin.rev i); have := i.isLt; unfold LL; omega

theorem LL_succ (m : ℕ) (lam : YoungDiagram) (h : lam.colLen 0 ≤ m) :
    LL (m + 1) lam = Fin.cons 0 (fun i => LL m lam i + 1) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [LL, rowLen_zero h]
  · simp only [LL, Fin.cons_succ, Fin.rev_succ, Fin.val_castSucc, Fin.val_succ]; omega

theorem EE_succ (m : ℕ) (lam nu : YoungDiagram) (h : lam.colLen 0 ≤ m) (h' : nu.colLen 0 ≤ m) :
    EE (m + 1) lam nu = EE m lam nu := by
  unfold EE
  rw [LL_succ m lam h, LL_succ m nu h', Matrix.det_succ_row_zero, Fin.sum_univ_succ, sum_eq_zero]
  · simp only [Matrix.of_apply, Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, add_zero]
    have : ee 0 0 = 1 := by simp [ee]
    rw [this, one_mul]
    congr 1
    ext i j
    simp [ee]
  · intro j _
    have : ee 0 (LL m nu j + 1) = 0 := by simp [ee]
    simp [this]

theorem EE_stab (m M : ℕ) (hM : m ≤ M) (lam nu : YoungDiagram) (h : lam.colLen 0 ≤ m) (h' : nu.colLen 0 ≤ m) :
    EE M lam nu = EE m lam nu := by
  induction M, hM using Nat.le_induction with
  | base => rfl
  | succ M hM ih => rw [EE_succ M lam nu (by omega) (by omega), ih]

theorem ee_zero {m : ℕ} (l k : Fin m → ℕ) (hl : Monotone l) (hk : Monotone k) (i0 : Fin m) (h : l i0 < k i0) :
    (Matrix.of fun i j : Fin m => ee (l i) (k j)).det = 0 := by
  rw [Matrix.det_apply']
  refine sum_eq_zero fun σ _ => ?_
  have : ∃ i, i0 ≤ i ∧ σ i ≤ i0 := by
    by_contra hc
    push Not at hc
    have h1 : (Ici i0).card ≤ (Ioi i0).card := by
      refine card_le_card_of_injOn σ ?_ (σ.injective.injOn)
      intro i hi
      simp only [mem_coe, mem_Ici, mem_Ioi] at hi ⊢
      exact hc i hi
    rw [Fin.card_Ici, Fin.card_Ioi] at h1
    have := i0.isLt
    omega
  obtain ⟨i, h1, h2⟩ := this
  refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) ?_)
  simp only [Matrix.of_apply, ee]
  rw [if_neg]
  have := hl h2; have := hk h1; omega

theorem EE_zero (m : ℕ) (lam nu : YoungDiagram) (h' : nu.colLen 0 ≤ m) (hn : ¬ nu ≤ lam) :
    EE m lam nu = 0 := by
  rw [← YoungDiagram.cells_subset_iff, not_subset] at hn
  obtain ⟨⟨r, j⟩, h1, h2⟩ := hn
  have hr : r < m := fst_lt h' h1
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen] at h1 h2
  refine ee_zero _ _ (LL_mono m lam).monotone (LL_mono m nu).monotone (Fin.rev ⟨r, hr⟩) ?_
  unfold LL
  rw [Fin.rev_rev]
  simp only
  omega

def gg (B t : ℕ) : ℚ := ∏ s ∈ range t, ((s : ℚ) - B)

theorem desc_prod (B' n : ℕ) : ∏ t ∈ range n, ((t : ℚ) - B') = (-1) ^ n * ((B'.descFactorial n : ℕ) : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, Nat.descFactorial_succ]
    by_cases h : n ≤ B'
    · push_cast [Nat.cast_sub h]; ring
    · rw [Nat.descFactorial_of_lt (by omega)]; simp

theorem MM_gg (B l k : ℕ) (hk : k ≤ B) : MM B l k * gg B k = gg B l * ee l k := by
  unfold MM ee
  split_ifs with h
  · have h1 : gg B l = gg B k * ∏ s ∈ Ico k l, ((s : ℚ) - B) := (prod_range_mul_prod_Ico _ h).symm
    have h2 : ∏ s ∈ Ico k l, ((s : ℚ) - B) = ∏ t ∈ range (l - k), ((t : ℚ) - (B - k : ℕ)) := by
      rw [prod_Ico_eq_prod_range]
      refine prod_congr rfl fun t _ => ?_
      push_cast [Nat.cast_sub hk]; ring
    rw [h1, h2, desc_prod, Nat.descFactorial_eq_factorial_mul_choose]
    have : ((l - k).factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  · simp

theorem gg_ne (B k : ℕ) (hk : k ≤ B) : gg B k ≠ 0 := by
  refine prod_ne_zero_iff.2 fun s hs => ?_
  have h1 : s < B := by have := mem_range.1 hs; omega
  have h2 : (s : ℚ) < B := by exact_mod_cast h1
  exact ne_of_lt (by linarith)

theorem det_MM (m A : ℕ) (lam nu : YoungDiagram) (h : lam.colLen 0 ≤ m) (h' : nu.colLen 0 ≤ m)
    (hk : ∀ j, LL m nu j ≤ A + (m - 1)) :
    (Matrix.of fun i j : Fin m => MM (A + (m - 1)) (LL m lam i) (LL m nu j)).det =
      EE m lam nu * contentProd lam nu (-(A : ℚ)) := by
  set B := A + (m - 1) with hB
  have h1 : (Matrix.of fun i j : Fin m => MM B (LL m lam i) (LL m nu j)).det * ∏ j, gg B (LL m nu j) =
      (∏ i, gg B (LL m lam i)) * EE m lam nu := by
    unfold EE
    rw [← Matrix.det_mul_column, mul_comm, ← Matrix.det_mul_row]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    rw [mul_comm, MM_gg _ _ _ (hk j)]
  have h2 : ∏ j, gg B (LL m nu j) ≠ 0 := prod_ne_zero_iff.2 fun j _ => gg_ne _ _ (hk j)
  by_cases hn : nu ≤ lam
  · have h3 : ∀ r, nu.rowLen r ≤ lam.rowLen r := by
      intro r
      by_contra hc
      have h4 : (r, lam.rowLen r) ∈ nu := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
      have h5 := YoungDiagram.cells_subset_iff.2 hn ((YoungDiagram.mem_cells _).2 h4)
      have h6 := YoungDiagram.mem_iff_lt_rowLen.1 ((YoungDiagram.mem_cells _).1 h5)
      omega
    have h4 : ∏ i, gg B (LL m lam i) = (∏ j, gg B (LL m nu j)) * contentProd lam nu (-(A : ℚ)) := by
      unfold contentProd
      rw [prod_cells lam nu m h, ← Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ Ico (nu.rowLen i) (lam.rowLen i),
        (-(A : ℚ) + ((i, j) : ℕ × ℕ).2 - ((i, j) : ℕ × ℕ).1)), ← Equiv.prod_comp Fin.revPerm
        (fun i : Fin m => ∏ j ∈ Ico (nu.rowLen i) (lam.rowLen i),
        (-(A : ℚ) + (((i : ℕ), j) : ℕ × ℕ).2 - (((i : ℕ), j) : ℕ × ℕ).1)), ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      have hle : LL m nu i ≤ LL m lam i := by unfold LL; have := h3 (Fin.rev i); omega
      rw [gg, ← prod_range_mul_prod_Ico _ hle, ← gg]
      congr 1
      unfold LL
      rw [← prod_Ico_add' (fun s : ℕ => (s : ℚ) - B)]
      refine prod_congr rfl fun j _ => ?_
      have hi := i.isLt
      have h7 : ((Fin.revPerm i : Fin m) : ℕ) + i + 1 = m := by
        rw [Fin.revPerm_apply, Fin.val_rev]; omega
      have h8 : B = A + ((Fin.revPerm i : Fin m) : ℕ) + i := by omega
      rw [h8]; push_cast; ring
    rw [h4] at h1
    apply mul_right_cancel₀ h2
    rw [h1]; ring
  · rw [EE_zero m lam nu h' hn] at h1 ⊢
    rw [mul_zero, mul_eq_zero] at h1
    rw [zero_mul]
    exact h1.resolve_right h2

theorem sm_gap {m : ℕ} {l : Fin m → ℕ} (hl : StrictMono l) : ∀ (d : ℕ) (a b : Fin m), (a : ℕ) + d = b → l a + d ≤ l b := by
  intro d
  induction d with
  | zero => intro a b h; have : a = b := Fin.ext (by simpa using h); rw [this]; simp
  | succ d ih =>
    intro a b h
    have hb := b.isLt
    have h1 := ih a ⟨a + d, by omega⟩ rfl
    have h2 := hl (show (⟨a + d, by omega⟩ : Fin m) < b from by rw [Fin.lt_def]; simp only; omega)
    omega

theorem sum_sm {S : Type} [CommRing S] (m q : ℕ) (f : (Fin m → ℕ) → S) :
    ∑ l ∈ sm (q + m) m, f l = ∑ lam ∈ diagramsIn (range m ×ˢ range q), f (LL m lam) := by
  symm
  refine sum_bij (fun lam _ => LL m lam) ?_ ?_ ?_ ?_
  · intro lam hl
    rw [mem_diag] at hl
    rw [show sm (q + m) m = (open Classical in (Fintype.piFinset fun _ : Fin m => range (q + m)).filter StrictMono) from rfl]
    simp only [mem_filter, Fintype.mem_piFinset, mem_range]
    refine ⟨fun i => ?_, LL_mono m lam⟩
    have h1 : lam.rowLen (Fin.rev i) ≤ q := by
      by_contra hc
      have h4 : (((Fin.rev i : Fin m) : ℕ), q) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
      have := hl ((YoungDiagram.mem_cells _).2 h4)
      simp at this
    have := i.isLt
    unfold LL; omega
  · intro lam hl mu hm h
    rw [mem_diag] at hl hm
    have hl' : lam.colLen 0 ≤ m := colLen_le_of fun c hc => by have := hl hc; simp at this; exact this.1
    have hm' : mu.colLen 0 ≤ m := colLen_le_of fun c hc => by have := hm hc; simp at this; exact this.1
    have h1 : ∀ r, lam.rowLen r = mu.rowLen r := by
      intro r
      by_cases hr : r < m
      · have := congrFun h (Fin.rev ⟨r, hr⟩)
        unfold LL at this
        rw [Fin.rev_rev] at this
        simpa using this
      · rw [rowLen_zero (by omega), rowLen_zero (by omega)]
    apply YoungDiagram.ext
    ext ⟨i, j⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, h1]
  · intro l hl
    rw [show sm (q + m) m = (open Classical in (Fintype.piFinset fun _ : Fin m => range (q + m)).filter StrictMono) from rfl] at hl
    simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hl
    obtain ⟨hb, hs⟩ := hl
    classical
    have hlow : IsLowerSet (((range m ×ˢ range q).filter (fun c => ∃ h : m - 1 - c.1 < m, c.2 + (m - 1 - c.1) < l ⟨m - 1 - c.1, h⟩) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      rintro ⟨i, j⟩ ⟨i', j'⟩ hle h
      have h1 : i' ≤ i := hle.1
      have h2 : j' ≤ j := hle.2
      simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at h ⊢
      obtain ⟨⟨a, b⟩, c, d⟩ := h
      refine ⟨⟨by omega, by omega⟩, by omega, ?_⟩
      have := sm_gap hs (i - i') ⟨m - 1 - i, c⟩ ⟨m - 1 - i', by omega⟩ (by simp only; omega)
      omega
    refine ⟨⟨_, hlow⟩, ?_, ?_⟩
    · rw [mem_diag]; exact filter_subset _ _
    · funext i
      have hi := i.isLt
      have h1 : l i + (m - 1 - i) < q + m := by
        have := sm_gap hs (m - 1 - i) i ⟨m - 1, by omega⟩ (by simp only; omega)
        have := hb ⟨m - 1, by omega⟩; omega
      have h2 : (i : ℕ) ≤ l i := by
        have := sm_gap hs i ⟨0, by omega⟩ i (by simp)
        omega
      have h3 : YoungDiagram.rowLen ⟨_, hlow⟩ (Fin.rev i) = l i - i := by
        refine eq_of_forall_lt_iff fun j => ?_
        rw [← YoungDiagram.mem_iff_lt_rowLen, ← YoungDiagram.mem_cells]
        simp only [mem_filter, mem_product, mem_range]
        have h5 : (Fin.rev i : ℕ) = m - 1 - i := by rw [Fin.val_rev]; omega
        have h6 : m - 1 - (Fin.rev i : ℕ) = i := by omega
        constructor
        · rintro ⟨_, a, b⟩
          have e : (⟨m - 1 - (Fin.rev i : ℕ), a⟩ : Fin m) = i := Fin.ext h6
          rw [e, h6] at b; omega
        · intro hj
          have a : m - 1 - (Fin.rev i : ℕ) < m := by omega
          have e : (⟨m - 1 - (Fin.rev i : ℕ), a⟩ : Fin m) = i := Fin.ext h6
          refine ⟨⟨by omega, by omega⟩, a, ?_⟩
          rw [e, h6]; omega
      change YoungDiagram.rowLen ⟨_, hlow⟩ (Fin.rev i) + (i : ℕ) = l i
      rw [h3]; omega
  · intros; rfl

theorem phi_exp {S : Type} [CommRing S] [Algebra ℚ S] (B Big k : ℕ) (t : S) (h1 : k < Big) (h2 : B < Big) :
    phi B t k = ∑ l ∈ range Big, algebraMap ℚ S (MM B l k) * t ^ l := by
  have e1 : phi B t k = ∑ i ∈ range (B - k + 1), algebraMap ℚ S (MM B (k + i) k) * t ^ (k + i) := by
    unfold phi
    rw [sub_eq_neg_add, add_pow, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold MM
    rw [if_pos (by omega), Nat.add_sub_cancel_left, map_mul, map_pow, map_neg, map_one, map_natCast, neg_pow, one_pow, pow_add]
    ring
  rw [e1]
  have e2 : ∑ i ∈ range (B - k + 1), algebraMap ℚ S (MM B (k + i) k) * t ^ (k + i) =
      ∑ l ∈ Ico k (k + (B - k + 1)), algebraMap ℚ S (MM B l k) * t ^ l := by
    rw [sum_Ico_eq_sum_range]; simp
  rw [e2]
  refine sum_subset ?_ ?_
  · intro l; simp only [mem_Ico, mem_range]; omega
  · intro l _ hl
    have : MM B l k = 0 := by
      unfold MM
      split_ifs with h
      · rw [Nat.choose_eq_zero_of_lt]; · simp
        simp only [mem_Ico] at hl; omega
      · rfl
    rw [this]; simp

theorem GG_big {m n : ℕ} (W : ℕ) (α : Fin m → ℕ) (β : Fin n → ℕ) (i : Fin m) (h : n * W + m ≤ α i) :
    GG (qW W) (W + 1) α β = 0 := by
  unfold GG
  refine sum_eq_zero fun σ _ => sum_eq_zero fun τ _ => sum_eq_zero fun K hK => if_neg ?_
  rintro ⟨h1, _⟩
  have hK' : ∀ i j, K i j < W + 1 := by simpa [bx] using hK
  have h2 : ∑ j, K i j ≤ n * W := by
    calc _ ≤ ∑ j : Fin n, W := sum_le_sum fun j _ => Nat.lt_succ_iff.1 (hK' i j)
      _ = _ := by simp
  have := h1 i; have := (σ i).isLt; omega

/-- the polynomial in `w` attached to `nu, eta` -/
noncomputable def gp (nu eta : YoungDiagram) : Polynomial ℚ :=
  GG pw (nu.card + nu.colLen 0 + 1) (LL (nu.colLen 0) nu) (LL (eta.colLen 0) eta)

theorem gp_stab1 {A : Type} [CommRing A] (p : ℕ → A) (hp : p 0 = 1) (Q : ℕ) (hQ : 0 < Q) (nu : YoungDiagram) {n : ℕ}
    (β : Fin n → ℕ) (m : ℕ) (hm : nu.colLen 0 ≤ m) :
    GG p Q (LL m nu) β = GG p Q (LL (nu.colLen 0) nu) β := by
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ M hM ih => rw [LL_succ M nu hM, GG_stab p hp Q hQ, ih]

theorem pw_zero : pw 0 = 1 := by simp [pw]

theorem gp_eq (nu eta : YoungDiagram) (m n Q : ℕ) (hm : nu.colLen 0 ≤ m) (hn : eta.colLen 0 ≤ n)
    (hQ : nu.card + nu.colLen 0 + 1 ≤ Q) :
    GG pw Q (LL m nu) (LL n eta) = gp nu eta := by
  unfold gp
  rw [GG_box pw hQ (LL (nu.colLen 0) nu) (LL (eta.colLen 0) eta) (fun i => (LL_lt nu _ i).trans_le (by omega)),
    gp_stab1 pw pw_zero Q (by omega) nu _ m hm, GG_symm, gp_stab1 pw pw_zero Q (by omega) eta _ n hn, GG_symm]

noncomputable def ld (nu eta : YoungDiagram) : ℚ := (gp nu eta).coeff nu.card

theorem ld_ne (nu eta : YoungDiagram) (h : nu.card = eta.card) : ld nu eta ≠ 0 := by
  unfold ld gp
  rw [(GG_deg _ _ _ _ (LL_sum nu _ le_rfl)).2, GG_lead _ nu.card _ _ (LL_sum nu _ le_rfl) (by rw [h]; exact LL_sum eta _ le_rfl)
    (fun i => (LL_lt nu _ i).trans_le (by omega))]
  exact mul_ne_zero (mul_ne_zero (by positivity) (ee_det _ (LL_mono _ _))) (ee_det _ (LL_mono _ _))

noncomputable def dd (nu eta : YoungDiagram) : Polynomial ℚ := Polynomial.C (ld nu eta)⁻¹ * gp nu eta

theorem dd_spec (nu eta : YoungDiagram) (h : nu.card = eta.card) :
    (dd nu eta).Monic ∧ (dd nu eta).natDegree = nu.card := by
  have h1 : (gp nu eta).natDegree ≤ nu.card := (GG_deg _ _ _ _ (LL_sum nu _ le_rfl)).1
  have h2 : (gp nu eta).coeff nu.card ≠ 0 := ld_ne nu eta h
  have h3 : (gp nu eta).natDegree = nu.card := le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero h2)
  have h4 : (dd nu eta).natDegree = nu.card := by
    unfold dd; rw [Polynomial.natDegree_C_mul (inv_ne_zero (ld_ne nu eta h)), h3]
  refine ⟨?_, h4⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, h4, dd, Polynomial.coeff_C_mul]
  exact inv_mul_cancel₀ h2

noncomputable def cc (lam mu nu eta : YoungDiagram) : ℚ :=
  (hookProd lam : ℚ) * (hookProd mu : ℚ) * EE (lam.colLen 0) lam nu * EE (mu.colLen 0) mu eta * ld nu eta

theorem hook_ne (lam : YoungDiagram) : (hookProd lam : ℚ) ≠ 0 := by
  rw [Nat.cast_ne_zero]
  unfold hookProd
  exact prod_ne_zero_iff.2 fun c _ => by omega

/-- value of the weight sums at a negative integer -/
theorem gW (W m n : ℕ) (nu eta : YoungDiagram) (hm : nu.colLen 0 ≤ m) (hn : eta.colLen 0 ≤ n) (h : nu.card = eta.card) :
    GG (qW W) (W + 1) (LL m nu) (LL n eta) = ld nu eta * (dd nu eta).eval (-(W : ℚ)) := by
  have h1 : (gp nu eta).eval (-(W : ℚ)) = GG (qW W) (W + 1) (LL m nu) (LL n eta) := by
    rw [← gp_eq nu eta m n (nu.card + m + 1) hm hn (by omega), GG_W W (nu.card + m + 1) _ _ (fun i => (LL_lt nu _ i).trans_le (by omega)),
      ← Polynomial.coe_evalRingHom, GG_map]
    congr 1
    funext k
    exact pw_eval W k
  rw [← h1, dd, Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ (ld_ne nu eta h), one_mul]

theorem contentProd_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (lam nu : YoungDiagram) (a : R) :
    φ (contentProd lam nu a) = contentProd lam nu (φ a) := by
  simp [contentProd, map_prod]

theorem negPow_nat {R : Type} [CommRing R] [Algebra ℚ R] (a : R) (U : ℕ) :
    negPow a (-(U : R)) = (1 - PowerSeries.C a * PowerSeries.X) ^ U := by
  ext k
  have h1 : (1 - PowerSeries.C a * PowerSeries.X) ^ U = ∑ i ∈ range (U + 1),
      PowerSeries.C ((-1) ^ i * (U.choose i : R) * a ^ i) * PowerSeries.X ^ i := by
    rw [sub_eq_neg_add, add_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [neg_pow, mul_pow]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, one_pow]
    ring
  have h2 : algebraMap ℚ R (1 / (k.factorial : ℚ)) * (ascPochhammer R k).eval (-(U : R)) = (-1) ^ k * (U.choose k : R) := by
    have := congrArg (algebraMap ℚ R) (pw_eval U k)
    unfold pw qW at this
    rw [Polynomial.eval_mul, Polynomial.eval_C, map_mul] at this
    have h3 : algebraMap ℚ R ((ascPochhammer ℚ k).eval (-(U : ℚ))) = (ascPochhammer R k).eval (-(U : R)) := by
      have h4 := Polynomial.hom_eval₂ (ascPochhammer ℚ k) (RingHom.id ℚ) (algebraMap ℚ R) (-(U : ℚ))
      rw [← ascPochhammer_map (algebraMap ℚ R), Polynomial.eval_map]
      simpa using h4
    rw [← h3, this]; simp
  rw [h1, map_sum]
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, mul_ite, mul_one, mul_zero]
  unfold negPow
  rw [PowerSeries.coeff_mk, h2, sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using h)]; simp

theorem alt_X {R : Type} [CommRing R] {m : ℕ} (x : Fin m → R) (l : Fin m → ℕ) :
    alt (fun i => PowerSeries.C (x i) * PowerSeries.X) l = PowerSeries.C (alt x l) * PowerSeries.X ^ (∑ i, l i) := by
  unfold alt
  rw [RingHom.map_det, ← prod_pow_eq_pow_sum, mul_comm, ← Matrix.det_mul_row]
  congr 1
  ext1 i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, mul_pow, map_pow]
  ring

theorem colLen_of_mem {lam : YoungDiagram} {m q : ℕ} (h : lam ∈ diagramsIn (range m ×ˢ range q)) : lam.colLen 0 ≤ m :=
  colLen_le_of fun c hc => by have := (mem_diag.1 h) hc; simp at this; exact this.1

open Classical in
/-- one term of the inner sum -/
theorem term_eq (U V W m n : ℕ) (lam mu nu eta : YoungDiagram) (h1 : lam.colLen 0 ≤ m) (h2 : mu.colLen 0 ≤ n)
    (h3 : nu.colLen 0 ≤ m) (h4 : eta.colLen 0 ≤ n) :
    GG (qW W) (W + 1) (LL m nu) (LL n eta) *
      ((Matrix.of fun i j : Fin m => MM (U + n * W + (m - 1)) (LL m lam i) (LL m nu j)).det *
       (Matrix.of fun i j : Fin n => MM (V + m * W + (n - 1)) (LL n mu i) (LL n eta j)).det) =
    if (nu ≤ lam ∧ eta ≤ mu) ∧ nu.card = eta.card then
      (1 / ((hookProd lam : ℚ) * (hookProd mu : ℚ))) * (cc lam mu nu eta * (dd nu eta).eval (-(W : ℚ)) *
      (contentProd lam nu (-((U + n * W : ℕ) : ℚ)) * contentProd mu eta (-((V + m * W : ℕ) : ℚ)))) else 0 := by
  by_cases hc : nu.card = eta.card
  swap
  · rw [if_neg (fun h => hc h.2), qW_zero_sum, zero_mul]
    rw [LL_sum nu m h3, LL_sum eta n h4]; omega
  by_cases hb1 : ∀ j, LL m nu j ≤ U + n * W + (m - 1)
  swap
  · push Not at hb1
    obtain ⟨j, hj⟩ := hb1
    have h0 : GG (qW W) (W + 1) (LL m nu) (LL n eta) = 0 := GG_big W _ _ j (by have := j.isLt; omega)
    rw [h0, zero_mul]
    rw [gW W m n nu eta h3 h4 hc] at h0
    have h5 := (mul_eq_zero.1 h0).resolve_left (ld_ne nu eta hc)
    rw [h5]; simp
  by_cases hb2 : ∀ j, LL n eta j ≤ V + m * W + (n - 1)
  swap
  · push Not at hb2
    obtain ⟨j, hj⟩ := hb2
    have h0 : GG (qW W) (W + 1) (LL m nu) (LL n eta) = 0 := by
      rw [GG_symm]; exact GG_big W _ _ j (by have := j.isLt; omega)
    rw [h0, zero_mul]
    rw [gW W m n nu eta h3 h4 hc] at h0
    have h5 := (mul_eq_zero.1 h0).resolve_left (ld_ne nu eta hc)
    rw [h5]; simp
  rw [det_MM m _ lam nu h1 h3 hb1, det_MM n _ mu eta h2 h4 hb2, gW W m n nu eta h3 h4 hc]
  by_cases hn : nu ≤ lam
  swap
  · rw [EE_zero m lam nu h3 hn, if_neg (fun h => hn h.1.1)]; simp
  by_cases he : eta ≤ mu
  swap
  · rw [EE_zero n mu eta h4 he, if_neg (fun h => he h.1.2)]; simp
  rw [if_pos ⟨⟨hn, he⟩, hc⟩, EE_stab _ m h1 lam nu le_rfl (colLen_mono hn), EE_stab _ n h2 mu eta le_rfl (colLen_mono he)]
  unfold cc
  have := hook_ne lam
  have := hook_ne mu
  field_simp

theorem inner_eq {R : Type} [CommRing R] [Algebra ℚ R] (U V W m n q : ℕ) (lam mu : YoungDiagram)
    (h1 : lam ∈ diagramsIn (range m ×ˢ range q)) (h2 : mu ∈ diagramsIn (range n ×ˢ range q)) :
    ∑ nu ∈ diagramsIn (range m ×ˢ range q), ∑ eta ∈ diagramsIn (range n ×ˢ range q),
      algebraMap ℚ R (GG (qW W) (W + 1) (LL m nu) (LL n eta) *
      ((Matrix.of fun i j : Fin m => MM (U + n * W + (m - 1)) (LL m lam i) (LL m nu j)).det *
       (Matrix.of fun i j : Fin n => MM (V + m * W + (n - 1)) (LL n mu i) (LL n eta j)).det)) =
    coefficient cc dd m n (-(U : R)) (-(V : R)) (-(W : R)) lam mu *
      algebraMap ℚ R (1 / ((hookProd lam : ℚ) * (hookProd mu : ℚ))) := by
  classical
  rw [← sum_product']
  have hterm := fun (p : YoungDiagram × YoungDiagram) (hp : p ∈ diagramsIn (range m ×ˢ range q) ×ˢ diagramsIn (range n ×ˢ range q)) =>
    congrArg (algebraMap ℚ R) (term_eq U V W m n lam mu p.1 p.2 (colLen_of_mem h1) (colLen_of_mem h2)
      (colLen_of_mem (mem_product.1 hp).1) (colLen_of_mem (mem_product.1 hp).2))
  rw [sum_congr rfl hterm]
  unfold coefficient
  rw [sum_mul]
  symm
  refine sum_subset_zero_on_sdiff ?_ ?_ ?_
  · rintro ⟨nu, eta⟩ hp
    simp only [mem_filter, mem_product, mem_diag] at hp h1 h2 ⊢
    exact ⟨hp.1.1.trans h1, hp.1.2.trans h2⟩
  · rintro ⟨nu, eta⟩ hp
    rw [mem_sdiff] at hp
    rw [if_neg, map_zero]
    rintro ⟨⟨a, b⟩, c⟩
    apply hp.2
    simp only [mem_filter, mem_product, mem_diag]
    exact ⟨⟨YoungDiagram.cells_subset_iff.2 a, YoungDiagram.cells_subset_iff.2 b⟩, c⟩
  · rintro ⟨nu, eta⟩ hp
    simp only [mem_filter, mem_product, mem_diag, YoungDiagram.cells_subset_iff] at hp
    rw [if_pos hp]
    simp only [map_mul, contentProd_map]
    have e1 : Polynomial.aeval (-(W : R)) (dd nu eta) = algebraMap ℚ R ((dd nu eta).eval (-(W : ℚ))) := by
      rw [← Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]; simp
    have e2 : algebraMap ℚ R (-((U + n * W : ℕ) : ℚ)) = -(U : R) + (n : R) * (-(W : R)) := by
      simp; ring
    have e3 : algebraMap ℚ R (-((V + m * W : ℕ) : ℚ)) = -(V : R) + (m : R) * (-(W : R)) := by
      simp; ring
    rw [e1, e2, e3]; ring

theorem nat_case {R : Type} [CommRing R] [Algebra ℚ R] [IsDomain R] {m n : ℕ} (x : Fin m → R) (y : Fin n → R)
    (hx : alt x (fun j => (j : ℕ)) ≠ 0) (hy : alt y (fun j => (j : ℕ)) ≠ 0) (U V W N : ℕ) :
    PowerSeries.coeff N ((∏ i, negPow (x i) (-(U : R))) * (∏ j, negPow (y j) (-(V : R))) *
      (∏ i, ∏ j, negPow (x i + y j) (-(W : R)))) =
    ∑ p ∈ (diagramsIn (range N ×ˢ range N) ×ˢ diagramsIn (range N ×ˢ range N)).filter
                (fun p => p.1.card + p.2.card = N),
              coefficient cc dd m n (-(U : R)) (-(V : R)) (-(W : R)) p.1 p.2 *
                algebraMap ℚ R (1 / ((hookProd p.1 : ℚ) * (hookProd p.2 : ℚ))) *
                (schur x p.1 * schur y p.2) := by
  classical
  obtain ⟨q, hq⟩ : ∃ q, q = U + V + n * W + m * W + N + 1 := ⟨_, rfl⟩
  let x' : Fin m → PowerSeries R := fun i => PowerSeries.C (x i) * PowerSeries.X
  let y' : Fin n → PowerSeries R := fun i => PowerSeries.C (y i) * PowerSeries.X
  have h0 := core U V W x' y' (q + m) (q + n) (by omega) (by omega)
  simp only [negPow_nat]
  have hL : ∏ i, ∏ j, (1 - PowerSeries.C (x i + y j) * PowerSeries.X) ^ W = ∏ i, ∏ j, (1 - (x' i + y' j)) ^ W := by
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    simp only [x', y', map_add, add_mul]
  rw [hL]
  set L := (∏ i, (1 - x' i) ^ U) * (∏ j, (1 - y' j) ^ V) * ∏ i, ∏ j, (1 - (x' i + y' j)) ^ W with hLd
  change PowerSeries.coeff N L = _
  have hdx : ∀ k ∈ sm (q + m) m, (Matrix.of fun i j => phi (U + n * W + (m - 1)) (x' i) (k j)).det =
      ∑ l ∈ sm (q + m) m, algebraMap ℚ (PowerSeries R) (Matrix.of fun i j => MM (U + n * W + (m - 1)) (l i) (k j)).det * alt x' l := by
    intro k hk
    exact CB (q + m) x' k (MM (U + n * W + (m - 1))) (phi (U + n * W + (m - 1))) fun i j =>
      phi_exp _ _ _ _ ((mem_sm.1 hk).1 j) (by have := i.isLt; omega)
  have hdy : ∀ k ∈ sm (q + n) n, (Matrix.of fun i j => phi (V + m * W + (n - 1)) (y' i) (k j)).det =
      ∑ l ∈ sm (q + n) n, algebraMap ℚ (PowerSeries R) (Matrix.of fun i j => MM (V + m * W + (n - 1)) (l i) (k j)).det * alt y' l := by
    intro k hk
    exact CB (q + n) y' k (MM (V + m * W + (n - 1))) (phi (V + m * W + (n - 1))) fun i j =>
      phi_exp _ _ _ _ ((mem_sm.1 hk).1 j) (by have := i.isLt; omega)
  rw [sum_congr rfl fun k hk => sum_congr rfl fun k' hk' => by rw [hdx k hk, hdy k' hk']] at h0
  simp only [sum_sm] at h0
  set Dm := diagramsIn (range m ×ˢ range q) with hDm
  set Dn := diagramsIn (range n ×ˢ range q) with hDn
  have h5 : L * (alt x' (fun j => (j : ℕ)) * alt y' (fun j => (j : ℕ))) =
      ∑ lam ∈ Dm, ∑ mu ∈ Dn, PowerSeries.C ((∑ nu ∈ Dm, ∑ eta ∈ Dn, algebraMap ℚ R (GG (qW W) (W + 1) (LL m nu) (LL n eta) *
      ((Matrix.of fun i j : Fin m => MM (U + n * W + (m - 1)) (LL m lam i) (LL m nu j)).det *
       (Matrix.of fun i j : Fin n => MM (V + m * W + (n - 1)) (LL n mu i) (LL n eta j)).det)))) * (alt x' (LL m lam) * alt y' (LL n mu)) := by
    rw [h0]
    simp only [map_sum, sum_mul, mul_sum]
    have hC : ∀ a : ℚ, algebraMap ℚ (PowerSeries R) a = PowerSeries.C (algebraMap ℚ R a) := fun a => PowerSeries.algebraMap_apply
    calc _ = ∑ nu ∈ Dm, ∑ lam ∈ Dm, ∑ mu ∈ Dn, ∑ eta ∈ Dn, PowerSeries.C (algebraMap ℚ R (GG (qW W) (W + 1) (LL m nu) (LL n eta) *
      ((Matrix.of fun i j : Fin m => MM (U + n * W + (m - 1)) (LL m lam i) (LL m nu j)).det *
       (Matrix.of fun i j : Fin n => MM (V + m * W + (n - 1)) (LL n mu i) (LL n eta j)).det))) * (alt x' (LL m lam) * alt y' (LL n mu)) := by
          refine sum_congr rfl fun nu _ => ?_
          rw [sum_comm (s := Dm) (t := Dn)]
          refine sum_comm.trans ?_
          refine sum_congr rfl fun mu _ => ?_
          refine sum_comm.trans ?_
          refine sum_congr rfl fun lam _ => sum_congr rfl fun eta _ => ?_
          simp only [hC, map_mul]
          ring
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun lam _ => ?_
          rw [sum_comm]
  rw [sum_congr rfl fun lam hl => sum_congr rfl fun mu hm => by rw [inner_eq U V W m n q lam mu hl hm]] at h5
  have h6 := congrArg (PowerSeries.coeff (N + (∑ i : Fin m, (i : ℕ) + ∑ i : Fin n, (i : ℕ)))) h5
  have h7 : ∀ (c : R) (a : ℕ), L * (PowerSeries.C c * PowerSeries.X ^ a) = PowerSeries.C c * (L * PowerSeries.X ^ a) := fun c a => by ring
  have hxx : ∀ l : Fin m → ℕ, alt x' l = PowerSeries.C (alt x l) * PowerSeries.X ^ (∑ i, l i) := fun l => alt_X x l
  have hyy : ∀ l : Fin n → ℕ, alt y' l = PowerSeries.C (alt y l) * PowerSeries.X ^ (∑ i, l i) := fun l => alt_X y l
  have h8 : alt x' (fun j => (j : ℕ)) * alt y' (fun j => (j : ℕ)) = PowerSeries.C (alt x (fun j => (j : ℕ)) * alt y (fun j => (j : ℕ))) *
      PowerSeries.X ^ (∑ i : Fin m, (i : ℕ) + ∑ i : Fin n, (i : ℕ)) := by
    rw [hxx, hyy, map_mul, pow_add]; ring
  rw [h8, h7, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow] at h6
  apply mul_left_cancel₀ (mul_ne_zero hx hy)
  rw [h6, map_sum, mul_sum]
  simp only [map_sum]
  rw [← sum_product']
  have h9 : ∀ p ∈ Dm ×ˢ Dn, PowerSeries.coeff (N + (∑ i : Fin m, (i : ℕ) + ∑ i : Fin n, (i : ℕ)))
      (PowerSeries.C (coefficient cc dd m n (-(U : R)) (-(V : R)) (-(W : R)) p.1 p.2 *
      algebraMap ℚ R (1 / ((hookProd p.1 : ℚ) * (hookProd p.2 : ℚ)))) * (alt x' (LL m p.1) * alt y' (LL n p.2))) =
      if p.1.card + p.2.card = N then alt x (fun j => (j : ℕ)) * alt y (fun j => (j : ℕ)) *
        (coefficient cc dd m n (-(U : R)) (-(V : R)) (-(W : R)) p.1 p.2 *
                algebraMap ℚ R (1 / ((hookProd p.1 : ℚ) * (hookProd p.2 : ℚ))) *
                (schur x p.1 * schur y p.2)) else 0 := by
    intro p hp
    rw [mem_product] at hp
    have a1 := colLen_of_mem hp.1
    have a2 := colLen_of_mem hp.2
    have : alt x' (LL m p.1) * alt y' (LL n p.2) = PowerSeries.C (alt x (LL m p.1) * alt y (LL n p.2)) *
        PowerSeries.X ^ (p.1.card + p.2.card + (∑ i : Fin m, (i : ℕ) + ∑ i : Fin n, (i : ℕ))) := by
      rw [hxx, hyy, LL_sum p.1 m a1, LL_sum p.2 n a2, map_mul, pow_add, pow_add, pow_add, pow_add]; ring
    rw [this, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, alt_LL x p.1 a1, alt_LL y p.2 a2, mul_ite, mul_one, mul_zero]
    refine if_congr (by omega) (by ring) rfl
  rw [sum_congr rfl h9, ← sum_filter]
  refine sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨lam, mu⟩ hp
    simp only [mem_filter, mem_product, mem_diag] at hp ⊢
    have key : ∀ nu : YoungDiagram, nu.card ≤ N → nu.cells ⊆ range N ×ˢ range N := by
      rintro nu hc ⟨i, j⟩ h
      have h1 := (YoungDiagram.mem_cells _).1 h
      have b1 := YoungDiagram.mem_iff_lt_rowLen.1 h1
      have b2 := YoungDiagram.mem_iff_lt_colLen.1 h1
      have b3 := rowLen_le_card nu i
      have b4 : nu.colLen j ≤ nu.card := by
        rw [YoungDiagram.colLen_eq_card]; exact card_le_card (filter_subset _ _)
      simp only [mem_product, mem_range]; omega
    exact ⟨⟨key lam (by omega), key mu (by omega)⟩, hp.2⟩
  · rintro ⟨lam, mu⟩ hp
    rw [mem_sdiff] at hp
    simp only [mem_filter, mem_product, mem_diag] at hp
    obtain ⟨⟨⟨b1, b2⟩, b3⟩, b4⟩ := hp
    have key : ∀ (nu : YoungDiagram) (M : ℕ), nu.colLen 0 ≤ M → nu.cells ⊆ range N ×ˢ range N → nu.cells ⊆ range M ×ˢ range q := by
      rintro nu M hc hs c h
      have a1 := fst_lt hc h
      have a2 := hs h
      simp only [mem_product, mem_range] at a2 ⊢; omega
    by_cases c1 : lam.colLen 0 ≤ m
    · by_cases c2 : mu.colLen 0 ≤ n
      · exact absurd ⟨⟨mem_diag.2 (key lam m c1 b1), mem_diag.2 (key mu n c2 b2)⟩, b3⟩ b4
      · simp only; rw [schur_vanish y mu (by omega)]; simp
    · simp only; rw [schur_vanish x lam (by omega)]; simp

/-- the difference of the two sides at `z^N` -/
noncomputable def Df {R : Type} [CommRing R] [Algebra ℚ R] {m n : ℕ} (x : Fin m → R) (y : Fin n → R) (u v w : R) (N : ℕ) : R :=
  PowerSeries.coeff N ((∏ i, negPow (x i) u) * (∏ j, negPow (y j) v) * (∏ i, ∏ j, negPow (x i + y j) w)) -
    ∑ p ∈ (diagramsIn (range N ×ˢ range N) ×ˢ diagramsIn (range N ×ˢ range N)).filter
                (fun p => p.1.card + p.2.card = N),
              coefficient cc dd m n u v w p.1 p.2 *
                algebraMap ℚ R (1 / ((hookProd p.1 : ℚ) * (hookProd p.2 : ℚ))) *
                (schur x p.1 * schur y p.2)

theorem negPow_map {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (a t : R) :
    PowerSeries.map (φ : R →+* S) (negPow a t) = negPow (φ a) (φ t) := by
  ext k
  unfold negPow
  have : φ ((ascPochhammer R k).eval t) = (ascPochhammer S k).eval (φ t) := by
    have := Polynomial.hom_eval₂ (ascPochhammer R k) (RingHom.id R) (φ : R →+* S) t
    rw [← ascPochhammer_map (φ : R →+* S), Polynomial.eval_map]
    simpa using this
  simp [this]

theorem schur_map {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) {m : ℕ} (x : Fin m → R)
    (lam : YoungDiagram) : φ (schur x lam) = schur (fun i => φ (x i)) lam := by
  unfold schur
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · have := MvPolynomial.comp_aeval (R := ℚ) x φ
    rw [← AlgHom.comp_apply, this]
    try rfl
  · simp

theorem Df_map {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) {m n : ℕ} (x : Fin m → R)
    (y : Fin n → R) (u v w : R) (N : ℕ) :
    φ (Df x y u v w N) = Df (fun i => φ (x i)) (fun i => φ (y i)) (φ u) (φ v) (φ w) N := by
  unfold Df
  have h1 : ∀ f : PowerSeries R, φ (PowerSeries.coeff N f) = PowerSeries.coeff N (PowerSeries.map (φ : R →+* S) f) := fun f => by
    rw [PowerSeries.coeff_map]; rfl
  rw [map_sub, h1, map_sum]
  simp only [map_mul, map_prod, negPow_map, map_add, schur_map, AlgHom.commutes]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  congr 2
  unfold coefficient
  rw [map_sum]
  refine sum_congr rfl fun q _ => ?_
  have h2 : ∀ (lam nu : YoungDiagram) (a : R), φ (contentProd lam nu a) = contentProd lam nu (φ a) := fun lam nu a =>
    contentProd_map (φ : R →+* S) lam nu a
  simp only [map_mul, h2, map_add, map_natCast, AlgHom.commutes, Polynomial.aeval_algHom_apply]

theorem Df_zero {R : Type} [CommRing R] [Algebra ℚ R] {m n : ℕ} (x : Fin m → R) (y : Fin n → R) (u v w : R) (N : ℕ) :
    Df x y u v w N = 0 := by
  let K := MvPolynomial (Fin m ⊕ Fin n) ℚ
  let T := MvPolynomial (Fin 3) K
  let X1 : Fin m → K := fun i => MvPolynomial.X (Sum.inl i)
  let Y1 : Fin n → K := fun i => MvPolynomial.X (Sum.inr i)
  have hX : alt X1 (fun j => (j : ℕ)) ≠ 0 := by
    change (Matrix.vandermonde X1).det ≠ 0
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j h
    exact Sum.inl_injective (MvPolynomial.X_injective h)
  have hY : alt Y1 (fun j => (j : ℕ)) ≠ 0 := by
    change (Matrix.vandermonde Y1).det ≠ 0
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j h
    exact Sum.inr_injective (MvPolynomial.X_injective h)
  have hT : Df (R := T) (fun i => MvPolynomial.C (X1 i)) (fun i => MvPolynomial.C (Y1 i)) (MvPolynomial.X 0) (MvPolynomial.X 1)
      (MvPolynomial.X 2) N = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range fun k : ℕ => (-(k : K))) (fun _ => ?_) ?_
    · exact Set.infinite_range_of_injective fun a b h => by
        have : (a : K) = b := neg_injective h
        exact_mod_cast this
    · intro t ht
      have ht' : ∀ i, ∃ k : ℕ, (-(k : K)) = t i := fun i => ht i (Set.mem_univ i)
      obtain ⟨U, hU⟩ := ht' 0
      obtain ⟨V, hV⟩ := ht' 1
      obtain ⟨W, hW⟩ := ht' 2
      let ev : T →ₐ[ℚ] K := (MvPolynomial.aeval (R := K) t).restrictScalars ℚ
      have e1 : ∀ p : T, MvPolynomial.eval t p = ev p := fun p => by
        change MvPolynomial.eval t p = MvPolynomial.aeval (R := K) t p
        first
          | rfl
          | (rw [MvPolynomial.aeval_def, MvPolynomial.eval]; rfl)
      rw [e1, Df_map, map_zero]
      have e2 : ∀ a : K, ev (MvPolynomial.C a) = a := fun a => MvPolynomial.aeval_C (R := K) t a
      have e3 : ∀ i, ev (MvPolynomial.X i) = t i := fun i => MvPolynomial.aeval_X (R := K) t i
      simp only [e2, e3, ← hU, ← hV, ← hW]
      unfold Df
      rw [nat_case X1 Y1 hX hY U V W N, sub_self]
  let φ1 : K →ₐ[ℚ] R := MvPolynomial.aeval (Sum.elim x y)
  letI : Algebra K R := φ1.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K R := IsScalarTower.of_algebraMap_eq fun q => (φ1.commutes q).symm
  let φ : T →ₐ[ℚ] R := (MvPolynomial.aeval (R := K) ![u, v, w]).restrictScalars ℚ
  have h := congrArg φ hT
  rw [Df_map, map_zero] at h
  have e2 : ∀ a : K, φ (MvPolynomial.C a) = φ1 a := fun a => by
    change MvPolynomial.aeval (R := K) ![u, v, w] (MvPolynomial.C a) = _
    rw [MvPolynomial.aeval_C]; rfl
  have e3 : ∀ i, φ (MvPolynomial.X i) = ![u, v, w] i := fun i => by
    change MvPolynomial.aeval (R := K) ![u, v, w] (MvPolynomial.X i) = _
    rw [MvPolynomial.aeval_X]
  have e4 : ∀ i, φ1 (X1 i) = x i := fun i => MvPolynomial.aeval_X (R := ℚ) (Sum.elim x y) (Sum.inl i)
  have e5 : ∀ i, φ1 (Y1 i) = y i := fun i => MvPolynomial.aeval_X (R := ℚ) (Sum.elim x y) (Sum.inr i)
  simp only [e2, e3, e4, e5] at h
  exact h

end KZ

open KZ in
theorem OMA.solution : type_of% @OMA.S_mo_410046_c2.main := by
  refine ⟨cc, dd, dd_spec, ?_⟩
  intro R _ _ m n x y u v w
  ext N
  rw [PowerSeries.coeff_mk]
  exact sub_eq_zero.1 (Df_zero x y u v w N)
