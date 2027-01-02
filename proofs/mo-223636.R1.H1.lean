import OMAReductions.R_mo_223636_R1

/-!
# Exact samples of Dehn functions of every degree at least three

For MathOverflow 223636, existence step R1.H1. Statement by @deepqntm.
The reduction and the reusable Filling lemmas are due to the work of
@JohnnyHBomb with Astra. @perturbedmuffin noted the parity issue for the
square presentation. Construction and formalization by Astra (OpenAI
Codex) for @deetilya.

Write d = t+3. The two stable generators induce the same triangular
automorphism, with opposite integer displacements in a lifted action.
A closed walk in the stable projection has one or two centres.
Comparing the costs at both centres controls the intermediate odd
half-lengths. At length 4dn the maximizing even radius is (d-1)n for
d = 3 and (d-1)n - 1 otherwise, for n ≥ 64d. The resulting d-th forward
difference is exactly 16d(d-1)^(d-1).
-/

noncomputable section
open OMA.S_mo_223636 OMA.R_mo_223636_R1.Filling
namespace Triangular
variable {t : ℕ}

/-! ## Binomial growth and inverse substitutions -/

section
/- Write d = t+3. The base letters 0 through t form an ordinary triangular
   chain. The last letter has an amplified tail. -/
def bin (i h : ℕ) := (h+i).choose i
def W (t h : ℕ) := 4 * bin (t+1) h + 2*(t+3)*bin t h - (3+2*(t+3))
def P (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => P t h + W t (h+1)

@[simp] lemma bin_zero (h : ℕ) : bin 0 h = 1 := by simp [bin]
@[simp] lemma bin_init (i : ℕ) : bin i 0 = 1 := by simp [bin]
lemma pascal (i h : ℕ) : bin (i+1) (h+1) = bin (i+1) h + bin i (h+1) := by
  unfold bin
  rw [show h+1+(i+1) = h+(i+1)+1 by omega, Nat.choose_succ_succ,
    show h+1+i = h+(i+1) by omega, add_comm]

lemma bin_mono (i : ℕ) : Monotone (bin i) := by
  apply monotone_nat_of_le_succ
  intro h
  cases i with
  | zero => simp
  | succ i => rw [pascal]; omega

lemma bin_pos (i h : ℕ) : 1 ≤ bin i h := by
  simpa using bin_mono i (Nat.zero_le h)

lemma bin_mono_i (h : ℕ) : Monotone (fun i => bin i h) := by
  apply monotone_nat_of_le_succ
  intro i
  cases h with
  | zero => simp
  | succ h => rw [pascal]; omega

lemma W_eq (t h : ℕ) :
    W t h + (3+2*(t+3)) = 4 * bin (t+1) h + 2*(t+3)*bin t h := by
  unfold W
  apply Nat.sub_add_cancel
  have := Nat.mul_le_mul_left (2*(t+3)) (bin_pos t h)
  have := bin_pos (t+1) h
  omega

lemma bin_le_W {i : ℕ} (hi : i ≤ t+1) (h : ℕ) : bin i h ≤ W t h := by
  apply (bin_mono_i h hi).trans
  change bin (t+1) h ≤ _
  have := W_eq t h
  have := Nat.mul_le_mul_left (2*(t+3)) (bin_pos t h)
  have := bin_pos (t+1) h
  omega

lemma W_pos (t h : ℕ) : 1 ≤ W t h :=
  (bin_pos (t+1) _).trans (bin_le_W le_rfl _)

@[simp] lemma W_init (t : ℕ) : W t 0 = 1 := by simp [W]; omega

def extra (t : ℕ) := if t = 0 then 0 else 2*(t+3)
lemma W_next (t h : ℕ) :
    W t (h+1) = W t h + (bin t (h+1)*4 + bin (t-1) (h+1)*extra t) := by
  have a := W_eq t (h+1)
  have b := W_eq t h
  rw [pascal] at a
  cases t with
  | zero => simp [extra] at a b ⊢; omega
  | succ t =>
    rw [pascal t h, mul_add (2*_) ] at a
    simp only [extra, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, mul_comm (bin t (h+1))]
    rw [pascal t h]
    omega

lemma W_mono (t : ℕ) : Monotone (W t) := by
  apply monotone_nat_of_le_succ
  intro h
  rw [W_next]; omega

lemma P_mono (t : ℕ) : Monotone (P t) := by
  apply monotone_nat_of_le_succ
  intro h
  rw [P]; omega

lemma P_eq (t h : ℕ) :
    P t h + (4+2*(t+3)) + (3+2*(t+3))*h =
      4 * bin (t+2) h + 2*(t+3)*bin (t+1) h := by
  induction h with
  | zero => simp [P]
  | succ h ih =>
    rw [P, pascal (t+1)]
    calc
      _ = (P t h + (4+2*(t+3)) + (3+2*(t+3))*h) +
          (W t (h+1) + (3+2*(t+3))) := by ring
      _ = _ := by rw [ih, W_eq, pascal t]; ring

abbrev I (t : ℕ) := Fin (t+2)
abbrev F (t : ℕ) := FreeGroup (I t)
abbrev G (t : ℕ) := FreeGroup (Fin (t+4))
abbrev S := Fin 2
abbrev K := FreeGroup S

def ix (t i : ℕ) : I t := ⟨min i (t+1), by omega⟩
def X (t i : ℕ) : F t := FreeGroup.of (ix t i)
lemma ix_val {i : ℕ} (hi : i ≤ t+1) : (ix t i).val = i := min_eq_left hi
lemma X_val (i : I t) : X t i.val = FreeGroup.of i := by
  unfold X
  rw [show ix t i.val = i from Fin.ext (ix_val (by omega))]

def seg (t : ℕ) : ℕ → F t
  | 0 => X t 0
  | i+1 => X t (i+1) * seg t i

def back (t i : ℕ) : F t :=
  if i = t+1 then X t i * (seg t t ^ 4 * seg t (t-1) ^ extra t)
  else seg t i
def front (t i : ℕ) : F t :=
  if i = t+1 then X t i * (X t t ^ 4 * X t (t-1) ^ extra t)⁻¹
  else X t i * (if i = 0 then 1 else X t (i-1))⁻¹
def α (t : ℕ) : F t →* F t := FreeGroup.lift fun i => front t i.val
def β (t : ℕ) : F t →* F t := FreeGroup.lift fun i => back t i.val

lemma α_low {i : ℕ} (hi : i ≤ t) :
    α t (X t i) = X t i * (if i = 0 then 1 else X t (i-1))⁻¹ := by
  rw [show α t (X t i) = front t i by simp [α, X, ix_val (by omega : i ≤ t+1)]]
  simp [front,show i ≠ t+1 by omega]
lemma β_low {i : ℕ} (hi : i ≤ t) : β t (X t i) = seg t i := by
  simp [β,X,ix_val (by omega : i ≤ t+1),back,show i ≠ t+1 by omega]

lemma α_top (t : ℕ) : α t (X t (t+1)) =
    X t (t+1) * (X t t ^ 4 * X t (t-1) ^ extra t)⁻¹ := by
  simp [α,X,ix_val (le_refl (t+1)),front]
lemma β_top (t : ℕ) : β t (X t (t+1)) =
    X t (t+1) * (seg t t ^ 4 * seg t (t-1) ^ extra t) := by
  simp [β,X,ix_val (le_refl (t+1)),back]

lemma α_seg {i : ℕ} (hi : i ≤ t) : α t (seg t i) = X t i := by
  induction i with
  | zero => simp [seg, α_low hi]
  | succ i ih => simp [seg,map_mul,α_low hi,ih (by omega),mul_assoc]

@[simp] lemma αβ (b : F t) : α t (β t b) = b := by
  have e : (α t).comp (β t) = MonoidHom.id _ := by
    ext i
    change α t (β t (FreeGroup.of i)) = FreeGroup.of i
    rw [← X_val i]
    by_cases h : i.val ≤ t
    · rw [β_low h,α_seg h]
    rw [show i.val = t+1 by omega,β_top,map_mul,α_top,map_mul,map_pow,map_pow,
      α_seg le_rfl,α_seg (Nat.sub_le _ _)]
    group
  exact DFunLike.congr_fun e b

@[simp] lemma βα (b : F t) : β t (α t b) = b := by
  have e : (β t).comp (α t) = MonoidHom.id _ := by
    ext i
    change β t (α t (FreeGroup.of i)) = FreeGroup.of i
    rw [← X_val i]
    by_cases h : i.val ≤ t
    · rw [α_low h,map_mul,β_low h]
      generalize i.val = j at *
      cases j with
      | zero => simp [seg]
      | succ j => simp [seg,β_low (by omega : j ≤ t),mul_assoc]
    rw [show i.val = t+1 by omega,α_top,map_mul,β_top,map_inv,map_mul,map_pow,map_pow,
      β_low le_rfl,β_low (Nat.sub_le _ _)]
    group
  exact DFunLike.congr_fun e b
end

/-! ## Weighted substitutions and local edits -/

section
/- A derivation records simultaneous length bounds at every future height.
   The Boolean flag certifies positivity, in which case the bounds are exact. -/
inductive Built (t : ℕ) : F t → (ℕ → ℕ) → Bool → Prop
  | one (q) : Built t 1 (fun _ => 0) q
  | low (q) {i} (h : i ≤ t) : Built t (X t i) (bin i) q
  | top (q) : Built t (X t (t+1)) (W t) q
  | mul {a b u v q} : Built t a u q → Built t b v q →
      Built t (a*b) (fun h => u h + v h) q
  | inv {a u} : Built t a u false → Built t a⁻¹ u false
  | weak {a u v} : Built t a u false → (∀ h, u h ≤ v h) → Built t a v false

variable {a b : F t} {u v : ℕ → ℕ} {q : Bool}

lemma Built.pow (ha : Built t a u q) (n : ℕ) :
    Built t (a^n) (fun h => u h*n) q := by
  induction n with
  | zero => simp only [pow_zero,mul_zero]; exact .one q
  | succ n ih => simp only [pow_succ, Nat.mul_succ]; exact ih.mul ha

lemma seg_built {i : ℕ} (hi : i ≤ t) (q : Bool) :
    Built t (seg t i) (fun h => bin i (h+1)) q := by
  induction i with
  | zero =>
    rw [seg, show (fun h => bin 0 (h+1)) = bin 0 by ext; simp]
    exact .low q hi
  | succ i ih =>
    rw [seg,show (fun h => bin (i+1) (h+1)) =
        (fun h => bin (i+1) h + bin i (h+1)) by ext; apply pascal]
    exact (Built.low q hi).mul (ih (by omega))

lemma Built.backward (ha : Built t a u q) :
    Built t (β t a) (fun h => u (h+1)) q := by
  induction ha with
  | one q => rw [map_one]; exact .one q
  | low q h => rw [β_low h]; exact seg_built h q
  | top q =>
    rw [β_top, show (fun h => W t (h+1)) =
      (fun h => W t h + (bin t (h+1)*4 + bin (t-1) (h+1)*extra t)) by ext; apply W_next]
    exact (Built.top q).mul (((seg_built le_rfl q).pow 4).mul
      ((seg_built (Nat.sub_le t 1) q).pow _))
  | mul _ _ ia ib => rw [map_mul]; exact ia.mul ib
  | inv _ ia => rw [map_inv]; exact ia.inv
  | weak _ h ia => exact ia.weak fun j => h (j+1)

lemma Built.forward (ha : Built t a u q) :
    Built t (α t a) (fun h => u (h+1)) false := by
  induction ha with
  | one q => rw [map_one]; exact .one _
  | @low q i hi =>
    rw [α_low hi]
    cases i with
    | zero =>
      simp only [if_true,inv_one,mul_one]
      exact (Built.low false hi).weak (by simp)
    | succ i =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      apply ((Built.low false hi).mul (Built.low false (by omega : i ≤ t)).inv).weak
      intro j
      rw [pascal]
      exact Nat.add_le_add_left (bin_mono i (Nat.le_succ _)) _
  | top q =>
    rw [α_top]
    apply ((Built.top false).mul (((Built.low false le_rfl).pow 4).mul
      ((Built.low false (Nat.sub_le t 1)).pow (extra t))).inv).weak
    intro j
    rw [W_next]
    exact Nat.add_le_add_left (Nat.add_le_add
      (Nat.mul_le_mul_right _ (bin_mono _ (Nat.le_succ _)))
      (Nat.mul_le_mul_right _ (bin_mono _ (Nat.le_succ _)))) _
  | mul _ _ ia ib => rw [map_mul]; exact ia.mul ib
  | inv _ ia => rw [map_inv]; exact ia.inv
  | weak _ h ia => exact ia.weak fun j => h (j+1)

def expn (a : F t) : ℤ :=
  (FreeGroup.lift (fun _ : I t => Multiplicative.ofAdd (1:ℤ)) a).toAdd
@[simp] lemma expn_mul (a b : F t) : expn (a*b) = expn a + expn b := by
  simp [expn]
@[simp] lemma expn_gen (i : I t) : expn (FreeGroup.of i) = 1 := by
  simp [expn]

lemma Built.exact_len (ha : Built t a u q) (hq : q = true) : expn a = u 0 := by
  induction ha with
  | one => simp [expn]
  | low => simp [X]
  | top => simp [X]
  | mul _ _ ia ib => simp [ia hq,ib hq]
  | inv | weak => contradiction

def enc (t : ℕ) : I t ⊕ S ≃ Fin (t+4) := finSumFinEquiv
def base (t : ℕ) : F t →* G t := FreeGroup.lift fun i => FreeGroup.of (enc t (.inl i))
def st (t : ℕ) : K →* G t := FreeGroup.lift fun i => FreeGroup.of (enc t (.inr i))
def U (t : ℕ) (s : S) := st t (FreeGroup.of s)
def rel (t : ℕ) (p : S × I t) : G t :=
  U t p.1 * base t (FreeGroup.of p.2) * (U t p.1)⁻¹ * (base t (α t (FreeGroup.of p.2)))⁻¹

def rules (t : ℕ) : Finset (G t) := Finset.univ.image (rel t)
abbrev R (t : ℕ) : Set (G t) := ↑(rules t)
lemma mem_R {x : G t} : x ∈ R t ↔ ∃ p, rel t p = x := by
  simp [R,rules]

def Ed (x y : G t) (n : ℕ) :=
  x*y⁻¹ ∈ Subgroup.normalClosure (R t) ∧ area (R t) (x*y⁻¹) ≤ n
lemma spec (t : ℕ) (x y : G t) (n : ℕ) :
    Ed x y n ↔ x*y⁻¹ ∈ Subgroup.normalClosure (R t) ∧ area (R t) (x*y⁻¹) ≤ n :=
  Iff.rfl

lemma Ed.conjugate {x y : G t} {n} (e : Ed x y n) (g : G t) :
    Ed (g*x*g⁻¹) (g*y*g⁻¹) n :=
  suffix_edit (spec t) (prefix_edit (spec t) _ e) _

lemma cross_gen (s : S) (i : I t) :
    Ed (U t s * base t (FreeGroup.of i) * (U t s)⁻¹)
      (base t (α t (FreeGroup.of i))) 1 :=
  step_cell (spec t) (mem_R.mpr ⟨(s,i),rfl⟩)

lemma Built.cross (ha : Built t a u q) (s : S) :
    Ed (U t s * base t a * (U t s)⁻¹) (base t (α t a)) (u 0) := by
  induction ha with
  | one => simp only [map_one,mul_one,mul_inv_cancel]; exact stay (spec t) _ _
  | low _ _ => rw [bin_init]; exact cross_gen _ _
  | top => rw [W_init]; exact cross_gen _ _
  | mul _ _ ia ib =>
    rw [map_mul,map_mul,map_mul]
    convert parallel (spec t) ia ib using 1
    group
  | inv _ ia =>
    simpa only [map_inv, mul_inv_rev, inv_inv, mul_assoc] using step_inv (spec t) ia
  | weak _ h ia => exact relax (spec t) ia (h _)

lemma Built.rev_cross (ha : Built t a u q) (s : S) :
    Ed ((U t s)⁻¹ * base t a * U t s) (base t (β t a)) (u 1) := by
  simpa only [αβ,inv_inv,inv_mul_cancel_left,mul_assoc,inv_mul_cancel,mul_one] using
    (Ed.conjugate (step_symm (spec t) (ha.backward.cross s)) (U t s)⁻¹)
end

/-! ## The central charge and the extremal word -/

section
/- The extra integer coordinate detects the full area of the extremal
   words. The free coordinate detects triviality of a base word. -/
abbrev State (t : ℕ) := F t × ℤ
abbrev Perm (t : ℕ) := Equiv.Perm (State t)
def Z (t : ℕ) (j : ℤ) : Perm t where
  toFun x := (x.1,x.2+j)
  invFun x := (x.1,x.2-j)
  left_inv := by intro x; simp
  right_inv := by intro x; simp

lemma Z_add (t : ℕ) (i j : ℤ) : Z t i * Z t j = Z t (i+j) := by
  ext x <;> simp [Z,add_comm,add_left_comm]
@[simp] lemma Z_zero (t : ℕ) : Z t 0 = 1 := by ext x <;> simp [Z]
lemma Z_inv (t : ℕ) (i : ℤ) : (Z t i)⁻¹ = Z t (-i) := by
  apply inv_eq_of_mul_eq_one_right
  rw [Z_add,add_neg_cancel,Z_zero]

def L (t : ℕ) : F t →* Perm t where
  toFun b := {
    toFun := fun x => (b*x.1,x.2)
    invFun := fun x => (b⁻¹*x.1,x.2)
    left_inv := by intro x; simp
    right_inv := by intro x; simp }
  map_one' := by ext x <;> simp
  map_mul' := by intro a b; ext x <;> simp [mul_assoc]

def sign (s : S) : ℤ := if s = 0 then -1 else 1
def act (t : ℕ) (s : S) : Perm t where
  toFun x := (α t x.1,x.2+sign s*expn x.1)
  invFun x := (β t x.1,x.2-sign s*expn (β t x.1))
  left_inv := by intro x; simp
  right_inv := by intro x; simp

def rho (t : ℕ) : G t →* Perm t :=
  FreeGroup.lift ((Sum.elim (fun i => L t (FreeGroup.of i)) (act t)) ∘ (enc t).symm)

lemma rho_U (t : ℕ) (s : S) : rho t (U t s) = act t s := by
  simp [rho,U,st]
lemma rho_base (b : F t) : rho t (base t b) = L t b := by
  have e : (rho t).comp (base t) = L t := by ext i : 1; simp [rho,base]
  exact DFunLike.congr_fun e b

lemma central (w : G t) (i : ℤ) : Commute (rho t w) (Z t i) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of j =>
    obtain ⟨j,rfl⟩ := (enc t).surjective j
    cases j with
    | inl j =>
      change Commute (rho t (base t (FreeGroup.of j))) (Z t i)
      rw [rho_base]
      rfl
    | inr s =>
      change Commute (rho t (U t s)) (Z t i)
      rw [rho_U]
      show act t s * Z t i = Z t i * act t s
      ext x <;> simp [act,Z,add_right_comm]
  | inv_of j ih => rw [map_inv]; exact ih.inv_left
  | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy

lemma act_pos (b : F t) (s : S) :
    act t s * L t b * (act t s)⁻¹ = Z t (sign s * expn b) * L t (α t b) := by
  ext x <;> simp [act,Z,L,expn_mul]; ring

lemma act_neg (b : F t) (s : S) :
    (act t s)⁻¹ * L t b * act t s =
    Z t (-(sign s * expn (β t b))) * L t (β t b) := by
  ext x <;> simp [act,Z,L,expn_mul]; ring

lemma rho_rel (p : S × I t) : rho t (rel t p) = Z t (sign p.1) := by
  simp only [rel,map_mul,map_inv,rho_U,rho_base,act_pos,expn_gen,mul_one,
    mul_inv_cancel_right]

lemma charge_cell {x : G t} (hx : x ∈ conjRels (R t)) :
    ∃ j : ℤ, rho t x = Z t j ∧ j ≤ 1 := by
  obtain ⟨g,r,hr,he⟩ := hx
  obtain ⟨p,rfl⟩ := mem_R.mp hr
  rcases he with rfl | rfl
  · refine ⟨sign p.1,?_,by unfold sign; split <;> decide⟩
    rw [map_mul,map_mul,map_inv,rho_rel,(central g _).eq,mul_inv_cancel_right]
  · refine ⟨-sign p.1,?_,by unfold sign; split <;> decide⟩
    rw [map_mul,map_mul,map_inv,map_inv,rho_rel,Z_inv,(central g _).eq,mul_inv_cancel_right]

lemma charge {x : G t} (hx : x ∈ Subgroup.normalClosure (R t)) :
    ∃ j : ℤ, rho t x = Z t j ∧ j ≤ (area (R t) x : ℤ) := by
  obtain ⟨l,hl,hc,rfl⟩ := minimal hx
  rw [← hl]
  clear hl hx
  induction l with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons a l ih =>
    obtain ⟨i,hi,li⟩ := charge_cell (hc a (by simp))
    obtain ⟨j,hj,lj⟩ := ih (fun b hb => hc b (List.mem_cons_of_mem _ hb))
    exact ⟨i+j,by rw [List.prod_cons,map_mul,hi,hj,Z_add],by simp only [List.length_cons]; omega⟩

lemma base_trivial {b : F t} (h : base t b ∈ Subgroup.normalClosure (R t)) : b = 1 := by
  obtain ⟨j,e,_⟩ := charge h
  rw [rho_base] at e
  simpa [L,Z] using congrArg (fun f : Perm t => (f (1,0)).1) e

def peakGen (t : ℕ) := X t (t+1)
def side (t : ℕ) (h : ℕ) (s : S) :=
  (U t s ^ h)⁻¹ * base t (peakGen t) * U t s ^ h
def out (t : ℕ) (h : ℕ) := (β t)^[h] (peakGen t)

lemma out_built (t h : ℕ) : Built t (out t h) (fun j => W t (j+h)) true := by
  induction h with
  | zero => exact .top true
  | succ h ih =>
    rw [out, Function.iterate_succ_apply']
    simpa only [out,Nat.add_right_comm _ 1 h, Nat.add_assoc] using ih.backward

lemma side_succ (t h : ℕ) (s : S) :
    side t (h+1) s = (U t s)⁻¹ * side t h s * U t s := by
  unfold side
  rw [pow_succ]; group

lemma side_ed (t h : ℕ) (s : S) : Ed (side t h s) (base t (out t h)) (P t h) := by
  induction h with
  | zero =>
    simp only [side,pow_zero,inv_one,one_mul,mul_one,out,Function.iterate_zero_apply]
    exact stay (spec t) _ _
  | succ h ih =>
    rw [side_succ,P,out,Function.iterate_succ_apply']
    have a := ih.conjugate (U t s)⁻¹
    rw [inv_inv] at a
    have b := (out_built t h).rev_cross s
    rw [Nat.add_comm 1 h] at b
    exact chain (spec t) a b

lemma rho_side (t h : ℕ) (s : S) :
    rho t (side t h s) = Z t (-(sign s * P t h)) * L t (out t h) := by
  induction h with
  | zero => simp [side,out,P,rho_base]
  | succ h ih =>
    rw [side_succ,map_mul,map_mul,map_inv,ih,← mul_assoc,
      (central (U t s) _).inv_left.eq, mul_assoc, mul_assoc, rho_U,
      ← mul_assoc (act t s)⁻¹,act_neg,← mul_assoc,Z_add]
    have e := (out_built t h).backward.exact_len rfl
    rw [e, zero_add, Nat.add_comm 1 h, P, Nat.cast_add, mul_add, neg_add,
      show out t (h+1) = β t (out t h) from Function.iterate_succ_apply' _ _ _]

lemma Ed.pow {x y : G t} {n : ℕ} (h : Ed x y n) (m : ℕ) :
    Ed (x^m) (y^m) (m*n) := by
  induction m with
  | zero => rw [pow_zero,pow_zero]; exact stay (spec t) _ _
  | succ m ih =>
    rw [pow_succ,pow_succ,Nat.succ_mul]
    exact parallel (spec t) ih h

lemma rho_pow (t h m : ℕ) (s : S) :
    rho t (side t h s ^ m) =
      Z t (m * (-(sign s * P t h))) * L t (out t h)^m := by
  have hc : Commute (Z t (-(sign s * P t h))) (L t (out t h)) := by
    rw [← rho_base]; exact (central _ _).symm
  have hz (j : ℤ) : Z t j ^ m = Z t (m*j) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ,ih,Z_add,Nat.cast_succ,add_mul,one_mul]
  rw [map_pow,rho_side,hc.mul_pow,hz]

lemma len_side (t h : ℕ) (s : S) (m : ℕ) :
    (side t h s ^ m).toWord.length ≤ h+m+h := by
  rw [side,show ((U t s ^ h)⁻¹ * base t (peakGen t) * U t s ^ h)^m =
    (U t s ^ h)⁻¹ * base t (peakGen t)^m * U t s ^ h by
      simpa only [MulAut.conj_apply,inv_inv] using (map_pow (MulAut.conj (U t s ^ h)⁻¹) (base t (peakGen t)) m).symm]
  apply (len_mul _ _).trans
  apply Nat.add_le_add
  · apply (len_mul _ _).trans
    rw [len_inv]
    simp [U,st,base,peakGen,X,FreeGroup.toWord_of_pow]
  · simp [U,st,FreeGroup.toWord_of_pow]

lemma witness (t h m : ℕ) :
    2*m*P t h ≤ dehn (R t) (4*h+2*m) := by
  let w := side t h 0 ^ m * (side t h 1 ^ m)⁻¹
  have hw : w ∈ Subgroup.normalClosure (R t) := by
    have he := parallel (spec t) ((side_ed t h 0).pow m)
      (step_inv (spec t) ((side_ed t h 1).pow m))
    simpa only [mul_inv_cancel,inv_one,mul_one] using he.1
  have hl : w.toWord.length ≤ 4*h+2*m := by
    apply (len_mul _ _).trans
    rw [len_inv]
    have := len_side t h 0 m
    have := len_side t h 1 m
    omega
  apply le_trans _ (at_most hw hl)
  obtain ⟨j,hj,bj⟩ := charge hw
  have hval : rho t w = Z t (2*m*P t h) := by
    unfold w
    rw [map_mul,map_inv,rho_pow,rho_pow,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,
      Z_inv,Z_add]
    congr 1
    norm_num [sign]
    ring
  rw [hval] at hj
  have he : (2:ℤ)*m*P t h = j := by
    simpa [Z] using congrArg (fun f : Perm t => (f (1,0)).2) hj
  exact_mod_cast he.le.trans bj
end

/-! ## Centres of a closed walk -/

section
section Walk
open FreeGroup
abbrev Step := S × Bool
def distK (x y : K) := (x⁻¹*y).toWord.length

lemma dist_swap (x y : K) : distK x y = distK y x := by
  unfold distK
  rw [← len_inv (x⁻¹*y),mul_inv_rev,inv_inv]
lemma dist_le (x y : K) : distK x y ≤ x.toWord.length + y.toWord.length :=
  (len_mul _ _).trans (by rw [len_inv])
lemma dist_prepend (x z y : K) :
    distK (x*z) y ≤ z.toWord.length + distK x y := by
  unfold distK
  rw [mul_inv_rev,mul_assoc]
  exact (len_mul _ _).trans (by rw [len_inv])

lemma separated {a : Step} {l r : List Step}
    (hl : IsReduced (a::l)) (hr : IsReduced r) (ha : ∀ b ∈ r.head?, a ≠ b) :
    distK (mk (a::l)) (mk r) = (a::l).length + r.length := by
  have hi : IsReduced (invRev (a::l)) := by
    rw [isReduced_iff_reduce_eq,reduce_invRev,hl.reduce_eq]
  have hj : IsReduced (invRev (a::l) ++ r) := by
    apply List.IsChain.append hi hr
    intro x hx y hy e
    rw [invRev_cons] at hx
    have ex : x = (a.1,!a.2) := by symm; simpa [invRev] using hx
    have hne := ha y hy
    subst x
    change a.1 = y.1 at e
    change (!a.2) = y.2
    cases a with
    | mk j u =>
      cases y with
      | mk k v =>
        simp only at e
        subst k
        cases u <;> cases v <;> simp_all
  unfold distK
  rw [inv_mk,mul_mk,toWord_mk,hj.reduce_eq,List.length_append,invRev_length]

lemma d_strip (a : Step) (l r : List Step) :
    distK (mk (a::l)) (mk (a::r)) = distK (mk l) (mk r) := by
  change distK (mk [a]*mk l) (mk [a]*mk r) = _
  unfold distK
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]

/- The edge from f to f·a is on a longest radius. A point is on
   the far side, or the geodesic from the end runs through f. -/
lemma fork (f : List Step) (a : Step) (b y : List Step)
    (hg : IsReduced (f ++ a::b)) (hy : IsReduced y) :
    distK (mk f * mk [a]) (mk y) + f.length + 1 ≤ y.length ∨
    distK (mk f) (mk y) + 1 + b.length ≤ distK (mk (f ++ a::b)) (mk y) := by
  induction f generalizing y with
  | nil =>
    by_cases h : ∃ r, y = a::r
    · obtain ⟨r,rfl⟩ := h
      left
      change distK (mk (a::[])) (mk (a::r)) + 0 + 1 ≤ _
      rw [d_strip]
      change distK 1 (mk r) + 0 + 1 ≤ _
      simpa [distK] using len_mk r
    · right
      have ha : ∀ c ∈ y.head?, a ≠ c := by
        cases y <;> simp_all [ne_comm]
      rw [List.nil_append,separated hg hy ha]
      change distK 1 (mk y) + 1 + b.length ≤ _
      have := len_mk y
      simp only [distK,inv_one,one_mul,List.length_cons]
      omega
  | cons x f ih =>
    by_cases h : ∃ r, y = x::r
    · obtain ⟨r,rfl⟩ := h
      have hi := ih r (List.IsChain.tail hg) (List.IsChain.tail hy)
      rw [mul_mk,List.cons_append,d_strip,List.cons_append,d_strip,d_strip,
        List.length_cons,List.length_cons]
      rw [mul_mk] at hi
      omega
    · right
      have ha : ∀ c ∈ y.head?, x ≠ c := by
        cases y <;> simp_all [ne_comm]
      rw [List.cons_append,separated (l := f ++ a::b) hg hy ha]
      have := (dist_le (mk (x::f)) (mk y)).trans (Nat.add_le_add (len_mk _) (len_mk _))
      simp only [List.length_cons,List.length_append] at this ⊢
      omega

lemma centres {V : Set K} {g : K} {M h : ℕ}
    (far : ∀ y ∈ V, y.toWord.length ≤ g.toWord.length)
    (tour : ∀ y ∈ V, g.toWord.length + distK g y + y.toWord.length ≤ M)
    (bound : M ≤ 4*h+3) :
    (∃ z : K, ∀ y ∈ V, distK z y ≤ h) ∨
    (4*h+2 ≤ M ∧ ∃ (f : K) (a : Step), ∀ y ∈ V,
      distK (f * mk [a]) y ≤ h ∨ distK f y ≤ h) := by
  by_cases small : g.toWord.length ≤ h
  · exact Or.inl ⟨1,fun y hy => by simpa [distK] using (far y hy).trans small⟩
  let k := g.toWord.length - h - 1
  have hk : k < g.toWord.length := by unfold k; omega
  obtain ⟨f,a,b,he,hb⟩ : ∃ (f : List Step) (a : Step) (b : List Step), g.toWord = f ++ a::b ∧ b.length = h := by
    have e : (g.toWord.drop k).length = h+1 := by rw [List.length_drop]; unfold k; omega
    have d := List.take_append_drop k g.toWord
    cases hd : g.toWord.drop k with
    | nil => simp [hd] at e
    | cons a b =>
      rw [hd] at d e
      exact ⟨_,a,b,d.symm,by simpa using e⟩
  have gl : g.toWord.length = f.length + (h+1) := by rw [he,List.length_append,List.length_cons,hb]
  have key (y : K) (hy : y ∈ V) :
      distK (mk f * mk [a]) y ≤ h ∨ 2*distK (mk f) y + 2*h + 2 ≤ M := by
    have hg : IsReduced (f ++ a::b) := he ▸ isReduced_toWord (x := g)
    have j := fork f a b y.toWord hg isReduced_toWord
    rw [mk_toWord,← he,mk_toWord,hb] at j
    have := (dist_le (mk f) y).trans (Nat.add_le_add_right (len_mk f) _)
    have := far y hy
    have := tour y hy
    omega
  by_cases hm : 4*h+2 ≤ M
  · right
    exact ⟨hm,mk f,a,fun y hy => by have := key y hy; omega⟩
  · left
    refine ⟨mk f * mk [a],fun y hy => ?_⟩
    have := key y hy
    have := dist_prepend (mk f) (mk [a]) y
    have := len_mk [a]
    simp only [List.length_singleton] at *
    omega
end Walk
end

/-! ## Carrying letters and sweeping from two centres -/

section
open FreeGroup (mk of)
def pay (t h : ℕ) (a : Step) := if a.2 then W t h else W t (h+1)

lemma one_more {b : F t} {h : ℕ} (hb : Built t b (fun j => W t (j+h)) false) (a : Step) :
    ∃ c, Ed (st t (mk [a]) * base t b * (st t (mk [a]))⁻¹) (base t c) (pay t h a) ∧
      Built t c (fun j => W t (j+(h+1))) false := by
  obtain ⟨s,_|_⟩ := a
  · change ∃ c, Ed (st t (of s)⁻¹ * base t b * (st t (of s)⁻¹)⁻¹) (base t c) (W t (h+1)) ∧ _
    rw [map_inv,inv_inv]
    refine ⟨β t b,?_,?_⟩
    · simpa only [U,Nat.add_comm 1 h] using hb.rev_cross s
    · simpa only [Nat.add_right_comm _ 1 h,Nat.add_assoc] using hb.backward
  · refine ⟨α t b,?_,?_⟩
    · change Ed (U t s * base t b * (U t s)⁻¹) _ (W t h)
      simpa only [zero_add] using hb.cross s
    · simpa only [Nat.add_right_comm _ 1 h,Nat.add_assoc] using hb.forward

lemma start_bound (i : I t) :
    Built t (of i) (fun j => W t (j+0)) false := by
  rw [← X_val i]
  by_cases hi : i.val ≤ t
  · exact (Built.low false hi).weak fun j => bin_le_W (by omega) _
  rw [show i.val = t+1 by omega]
  exact Built.top false

lemma carry_list (l : List Step) (b : F t)
    (hb : Built t b (fun j => W t (j+0)) false) :
    ∃ c, Ed (st t (mk l) * base t b * (st t (mk l))⁻¹) (base t c) (P t l.length) ∧
      Built t c (fun j => W t (j+l.length)) false := by
  induction l with
  | nil =>
    change ∃ c, Ed (st t 1 * base t b * (st t 1)⁻¹) _ _ ∧ _
    simp only [map_one,one_mul,inv_one,mul_one]
    exact ⟨b,stay (spec t) _ _,hb⟩
  | cons a l ih =>
    obtain ⟨c,hc,hc'⟩ := ih
    obtain ⟨d,e,hb'⟩ := one_more hc' a
    refine ⟨d,?_,hb'⟩
    have hx : pay t l.length a ≤ W t (l.length+1) := by
      unfold pay
      split
      · exact W_mono t (Nat.le_succ _)
      · exact le_rfl
    have he := chain (spec t) (hc.conjugate (st t (mk [a]))) (relax (spec t) e hx)
    rw [show mk (a::l) = mk [a] * mk l from rfl,map_mul,List.length_cons,P]
    simpa only [mul_inv_rev,mul_assoc] using he

lemma carry {h : ℕ} {x : K} (hx : x.toWord.length ≤ h)
    {b : F t} (hb : Built t b (fun j => W t (j+0)) false) :
    ∃ c, Ed (st t x * base t b * (st t x)⁻¹) (base t c) (P t h) ∧
      Built t c (fun j => W t (j+h)) false := by
  obtain ⟨c,hc,hi⟩ := carry_list x.toWord b hb
  rw [FreeGroup.mk_toWord] at hc
  exact ⟨c,relax (spec t) hc (P_mono t hx),
    hi.weak fun j => W_mono t (Nat.add_le_add_left hx _)⟩

def Move (t h : ℕ) (x : K) (b : F t) (m : ℕ) :=
  ∃ c, Ed (st t x * base t b * (st t x)⁻¹) (base t c) (P t h + m)

lemma short_move {h : ℕ} {x : K} (hx : x.toWord.length ≤ h)
    {b : F t} (hb : Built t b (fun j => W t (j+0)) false) : Move t h x b 0 := by
  obtain ⟨c,hc,_⟩ := carry hx hb
  exact ⟨c,hc⟩

lemma long_move {h : ℕ} {x : K} (hx : x.toWord.length ≤ h)
    {b : F t} (hb : Built t b (fun j => W t (j+0)) false) (a : Step) :
    Move t h (mk [a] * x) b (pay t h a) := by
  obtain ⟨c,hc,hc'⟩ := carry hx hb
  obtain ⟨d,e,_⟩ := one_more hc' a
  refine ⟨d,?_⟩
  rw [map_mul]
  simpa only [mul_inv_rev,mul_assoc] using chain (spec t) (hc.conjugate (st t (mk [a]))) e

/- Prefix positions in the projection onto the two stable letters. -/
open FreeGroup (mk of mul_mk)
abbrev Letter (t : ℕ) := Fin (t+4) × Bool
def proj (t : ℕ) : G t →* K :=
  FreeGroup.lift ((Sum.elim (fun _ => 1) FreeGroup.of) ∘ (enc t).symm)
lemma proj_base (b : F t) : proj t (base t b) = 1 := by
  have e : (proj t).comp (base t) = 1 := by ext i; simp [proj,base]
  exact DFunLike.congr_fun e b
lemma proj_st (y : K) : proj t (st t y) = y := by
  have e : (proj t).comp (st t) = MonoidHom.id _ := by ext i; simp [proj,st]
  exact DFunLike.congr_fun e y

lemma proj_closed {w : G t} (hw : w ∈ Subgroup.normalClosure (R t)) : proj t w = 1 := by
  have sub : Subgroup.normalClosure (R t) ≤ (proj t).ker := by
    apply Subgroup.normalClosure_le_normal
    intro r hr
    obtain ⟨p,rfl⟩ := mem_R.mp hr
    change proj t (rel t p) = 1
    simp only [rel,map_mul,map_inv,proj_base,mul_one,mul_inv_cancel,inv_one]
  exact sub hw

lemma classify (a : Letter t) :
    (∃ b : F t, mk [a] = base t b ∧ Built t b (fun j => W t (j+0)) false) ∨
    (∃ x : K, mk [a] = st t x ∧ x.toWord.length = 1) := by
  obtain ⟨i,e⟩ := a
  obtain ⟨i,rfl⟩ := (enc t).surjective i
  cases i with
  | inl j =>
    left
    cases e
    · exact ⟨(of j)⁻¹,by rw [map_inv]; rfl,(start_bound j).inv⟩
    · exact ⟨of j,rfl,start_bound j⟩
  | inr s =>
    right
    cases e
    · exact ⟨(of s)⁻¹,by rw [map_inv]; rfl,by rw [len_inv]; simp⟩
    · exact ⟨of s,rfl,by simp⟩

def steps (l : List (Letter t)) :=
  (l.map fun a => (proj t (mk [a])).toWord.length).sum
lemma steps_cons (a : Letter t) (l : List (Letter t)) :
    steps (a::l) = (proj t (mk [a])).toWord.length + steps l := by simp [steps]
lemma steps_append (l r : List (Letter t)) : steps (l++r) = steps l + steps r := by
  simp [steps]
lemma proj_len (l : List (Letter t)) : (proj t (mk l)).toWord.length ≤ steps l := by
  induction l with
  | nil => change (proj t 1).toWord.length ≤ _; simp
  | cons a l ih =>
    rw [show mk (a::l) = mk [a]*mk l from rfl,map_mul,steps_cons]
    exact (len_mul _ _).trans (Nat.add_le_add_left ih _)

def visits (l : List (Letter t)) (y : K) : Set K :=
  {z | ∃ a b, l = a ++ b ∧ z = y * proj t (mk a)}
lemma here (l : List (Letter t)) (y : K) : y ∈ visits l y := by
  exact ⟨[],l,rfl,by change y = y * proj t 1; simp⟩

lemma after (a : Letter t) (l : List (Letter t)) (y : K) :
    visits l (y * proj t (mk [a])) ⊆ visits (a::l) y := by
  rintro z ⟨p,r,rfl,rfl⟩
  exact ⟨a::p,r,rfl,by rw [show mk (a::p) = mk [a]*mk p from rfl,map_mul,mul_assoc]⟩

lemma ordered_tour (p m r : List (Letter t)) (hc : proj t (mk (p++m++r)) = 1) :
    (proj t (mk p)).toWord.length + distK (proj t (mk p)) (proj t (mk (p++m))) +
      (proj t (mk (p++m))).toWord.length ≤ steps (p++m++r) := by
  rw [← mul_mk,map_mul] at hc
  have e : proj t (mk (p++m)) = (proj t (mk r))⁻¹ := eq_inv_of_mul_eq_one_left hc
  have d : distK (proj t (mk p)) (proj t (mk (p++m))) = (proj t (mk m)).toWord.length := by
    rw [distK,← mul_mk,map_mul,inv_mul_cancel_left]
  rw [d,e,len_inv,steps_append,steps_append]
  exact Nat.add_le_add (Nat.add_le_add (proj_len _) (proj_len _)) (proj_len _)

lemma visit_tour {l : List (Letter t)} (hc : proj t (mk l) = 1)
    (x y : K) (hx : x ∈ visits l 1) (hy : y ∈ visits l 1) :
    x.toWord.length + distK x y + y.toWord.length ≤ steps l := by
  obtain ⟨p,r,rfl,rfl⟩ := hx
  obtain ⟨q,s,he,rfl⟩ := hy
  simp only [one_mul]
  rcases List.append_eq_append_iff.mp he with ⟨m,rfl,rfl⟩ | ⟨m,rfl,rfl⟩
  · rw [← List.append_assoc] at hc ⊢
    exact ordered_tour p m s hc
  · rw [dist_swap]
    have := ordered_tour q m r hc
    omega

lemma farthest (l : List (Letter t)) :
    ∃ g ∈ visits l 1, ∀ y ∈ visits l 1, y.toWord.length ≤ g.toWord.length := by
  have hf : (visits l 1).Finite := by
    apply ((List.finite_length_le (Fin (t+4) × Bool) l.length).image
      (fun a => (1:K) * proj t (mk a))).subset
    rintro z ⟨a,b,rfl,rfl⟩
    exact ⟨a,by simp,rfl⟩
  obtain ⟨g,hg,hmax⟩ := hf.toFinset.exists_max_image (fun y => y.toWord.length)
    ⟨1,hf.mem_toFinset.mpr (here l 1)⟩
  exact ⟨g,hf.mem_toFinset.mp hg,fun y hy => hmax y (hf.mem_toFinset.mpr hy)⟩

open FreeGroup (mk of mul_mk)

def Bring (z y : K) (l : List (Letter t)) (n : ℕ) :=
  ∃ b, Ed (st t (z⁻¹*y) * mk l * (st t (z⁻¹*(y*proj t (mk l))))⁻¹) (base t b) n

lemma Bring.empty (z y : K) : Bring (t := t) z y [] 0 := by
  refine ⟨1,?_⟩
  change Ed (st t (z⁻¹*y) * 1 * (st t (z⁻¹*(y*proj t 1)))⁻¹) _ 0
  simp only [map_one,mul_one,mul_inv_cancel]
  exact stay (spec t) _ _

lemma Bring.stable {z y x : K} {a : Letter t} {l : List (Letter t)} {n : ℕ}
    (he : mk [a] = st t x) (hb : Bring z (y*x) l n) : Bring z y (a::l) n := by
  obtain ⟨b,hb⟩ := hb
  refine ⟨b,?_⟩
  rw [show mk (a::l) = mk [a]*mk l from rfl,he,map_mul (proj t),proj_st]
  simpa only [map_mul,mul_assoc] using hb

lemma Bring.letter {z y : K} {a : Letter t} {l : List (Letter t)} {n h m : ℕ}
    {b : F t} (he : mk [a] = base t b) (hm : Move t h (z⁻¹*y) b m)
    (hb : Bring z y l n) : Bring z y (a::l) (P t h+m+n) := by
  obtain ⟨c,hc⟩ := hm
  obtain ⟨d,hd⟩ := hb
  refine ⟨c*d,?_⟩
  rw [show mk (a::l) = mk [a]*mk l from rfl,he,map_mul (proj t),proj_base,one_mul,map_mul (base t)]
  convert parallel (spec t) hc hd using 1
  group

def Cover (t h : ℕ) (f g : K) (u v : ℕ) (V : Set K) :=
  ∀ y ∈ V, ∀ b : F t, Built t b (fun j => W t (j+0)) false →
    (Move t h (f⁻¹*y) b u ∧ Move t h (g⁻¹*y) b 0) ∨
    (Move t h (f⁻¹*y) b 0 ∧ Move t h (g⁻¹*y) b v)

lemma sweep {h u v : ℕ} {f g y : K} {l : List (Letter t)}
    (hc : Cover t h f g u v (visits l y)) :
    ∃ i j : ℕ, i+j+steps l = l.length ∧
      Bring f y l ((i+j)*P t h+i*u) ∧ Bring g y l ((i+j)*P t h+j*v) := by
  induction l generalizing y with
  | nil => exact ⟨0,0,rfl,by simpa using Bring.empty (t:=t) f y,
      by simpa using Bring.empty (t:=t) g y⟩
  | cons a l ih =>
    obtain ⟨i,j,he,hf,hg⟩ := ih (y := y * proj t (mk [a]))
      (fun x hx => hc x (after a l y hx))
    rw [steps_cons,List.length_cons]
    rcases classify a with ⟨b,eb,hb⟩ | ⟨x,ex,hx⟩
    · rw [eb,proj_base,mul_one] at hf hg
      rw [eb,proj_base,FreeGroup.toWord_one,List.length_nil]
      rcases hc y (here _ _) b hb with ⟨bf,bg⟩ | ⟨bf,bg⟩
      · refine ⟨i+1,j,by omega,?_,?_⟩
        · convert Bring.letter eb bf hf using 1; ring
        · convert Bring.letter eb bg hg using 1; ring
      · refine ⟨i,j+1,by omega,?_,?_⟩
        · convert Bring.letter eb bf hf using 1; ring
        · convert Bring.letter eb bg hg using 1; ring
    · rw [ex,proj_st] at hf hg
      rw [ex,proj_st,hx]
      exact ⟨i,j,by omega,Bring.stable ex hf,Bring.stable ex hg⟩

lemma finish {l : List (Letter t)} (hw : mk l ∈ Subgroup.normalClosure (R t))
    {z : K} {n : ℕ} (hb : Bring z 1 l n) : area (R t) (mk l) ≤ n := by
  obtain ⟨b,hb⟩ := hb
  simp only [proj_closed hw,mul_one] at hb
  let a := st t z⁻¹
  have hh : a * mk l * a⁻¹ ∈ Subgroup.normalClosure (R t) :=
    Subgroup.normalClosure_normal.conj_mem _ hw _
  have hm := (Subgroup.normalClosure (R t)).mul_mem ((Subgroup.normalClosure (R t)).inv_mem hb.1) hh
  change (a * mk l * a⁻¹ * (base t b)⁻¹)⁻¹ * (a * mk l * a⁻¹) ∈ Subgroup.normalClosure (R t) at hm
  rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one] at hm
  rw [base_trivial hm,map_one] at hb
  have he : area (R t) (a * mk l * a⁻¹) ≤ n := by simpa only [inv_one,mul_one] using hb.2
  have := (cost_conj hh a⁻¹).trans he
  simpa only [inv_inv,inv_mul_cancel_left, mul_assoc,inv_mul_cancel,mul_one] using this

lemma split_cover {V : Set K} {h : ℕ} {f : K} {a : Step}
    (hc : ∀ y ∈ V, distK (f * mk [a]) y ≤ h ∨ distK f y ≤ h) (t : ℕ) :
    Cover t h f (f * mk [a]) (pay t h a) (pay t h (a.1,!a.2)) V := by
  intro y hy b hb
  rcases hc y hy with e | e
  · refine Or.inl ⟨?_,short_move e hb⟩
    have := long_move e hb a
    rwa [mul_inv_rev,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul] at this
  · refine Or.inr ⟨short_move e hb,?_⟩
    rw [mul_inv_rev,mul_assoc, FreeGroup.inv_mk]
    exact long_move e hb (a.1,!a.2)

open FreeGroup (mk)
lemma balanced {i j p u v a : ℕ} (hu : 0 < u)
    (hf : a ≤ (i+j)*p+i*u) (hg : a ≤ (i+j)*p+j*v) :
    4*a ≤ (i+j)*(4*p+u+v) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < u+v by omega)
  have h : 4*u*v ≤ (u+v)*(u+v) := by
    have hh : 4*(u:ℤ)*v ≤ (u+v)*(u+v) := by nlinarith [sq_nonneg ((u:ℤ)-v)]
    exact_mod_cast hh
  have h1 := Nat.mul_le_mul_right v hf
  have h2 := Nat.mul_le_mul_right u hg
  nlinarith only [h1,h2,Nat.mul_le_mul_left (i+j) h]

lemma envelope (t m : ℕ) : ∃ A h : ℕ,
    (A+4*h ≤ m ∧ dehn (R t) m ≤ A*P t h) ∨
    (A+4*h+2 ≤ m ∧ 4*dehn (R t) m ≤ A*(4*P t h+W t h+W t (h+1))) := by
  obtain ⟨w,hw,hm,he⟩ := worst (R t) m
  let l := w.toWord
  have hl : mk l = w := FreeGroup.mk_toWord
  rw [← hl] at hm he
  change l.length ≤ m at hw
  let h := steps l / 4
  have hm' : 4*h ≤ steps l := by unfold h; omega
  obtain ⟨g,hg,hfar⟩ := farthest l
  rcases centres hfar (fun y hy => visit_tour (proj_closed hm) g y hg hy)
    (show steps l ≤ 4*h+3 by unfold h; omega) with ⟨z,hz⟩ | ⟨hs,f,a,ha⟩
  · have hc : Cover t h z z 0 0 (visits l 1) := by
      intro y hy b hb
      exact Or.inl ⟨short_move (hz y hy) hb,short_move (hz y hy) hb⟩
    obtain ⟨i,j,hi,hf,_⟩ := sweep hc
    refine ⟨i+j,h,Or.inl ⟨by omega,?_⟩⟩
    simpa only [he,mul_zero,add_zero] using finish hm hf
  · obtain ⟨i,j,hi,hf,hg'⟩ := sweep (split_cover ha t)
    refine ⟨i+j,h,Or.inr ⟨by omega,?_⟩⟩
    have hp : 0 < pay t h a := by unfold pay; split <;> apply W_pos
    have he' := balanced hp (finish hm hf) (finish hm hg')
    rw [he] at he'
    cases a with
    | mk s e =>
      cases e <;> simp [pay,add_assoc,add_left_comm,add_comm] at he' ⊢ <;> exact he'
end

/-! ## Signs of the parity increments -/

section
/- Exact increments of the interlaced even and odd bounds, multiplied
   by a positive constant. Put x = -2d(h-(d-1)n) - (d-1). -/
def inc₀ (d h u v p x : ℤ) := (2*h+x)*(u+v) - 4*(d-1)*p
def inc₁ (d h u v p x : ℤ) := (2*h+x)*(3*v-u) - 4*(d-1)*(p+v)

def remn (d h x : ℤ) :=
  4*(d-2)*(3+2*d)*h - 2*x*(3+2*d) + 4*(d-1)*(4+2*d)
def z₀ (d h b e c x : ℤ) :=
  (8*x-16*d)*c + 2*d*(x-2*(d-2))*b + 2*(d+2)*(x-2)*e + remn d h x
def z₁ (d h b e c x : ℤ) :=
  (8*x-16*(d+1))*c - 2*d*(x-2*(d-2))*b +
    2*(d+2)*(3*(x-2)-4*(d-1))*e + remn d h x + 4*(d-1)*(3+2*d)

lemma expand_inc {d h b e c p u v : ℤ}
    (hu : u + (3+2*d) = 4*c + 2*d*b)
    (hv : v + (3+2*d) = 4*c + (4+2*d)*e)
    (hp : (d-1)*(p+(4+2*d)+(3+2*d)*h) = (4*h+(d-1)*(4+2*d))*c)
    (hb : (h+(d-2))*b = (d-2)*c)
    (he : (h+1)*e = (d-2)*c) (x : ℤ) :
    inc₀ d h u v p x = z₀ d h b e c x ∧ inc₁ d h u v p x = z₁ d h b e c x := by
  unfold inc₀ inc₁ z₀ z₁ remn
  constructor
  · linear_combination (2*h+x)*hu + (2*h+x)*hv - 4*hp + 4*d*hb + 4*(d+2)*he
  · linear_combination -(2*h+x)*hu + (3*(2*h+x)-4*(d-1))*hv - 4*hp -
      4*d*hb + 12*(d+2)*he

/- In the large-height regime c ≥ 32de. Expanding in the nonnegative
   gaps between the consecutive binomial coefficients gives four
   polynomials with nonnegative coefficients. -/
lemma cert {d h b e c : ℤ} (hd : 4 ≤ d) (hh : 0 ≤ h) (hb : h+1 ≤ b)
    (he : b ≤ e) (hc : 32*d*e ≤ c) :
    0 ≤ z₀ d h b e c (3*d+1) ∧ 0 ≤ z₁ d h b e c (3*d+1) ∧
    z₀ d h b e c (d+1) ≤ 0 ∧ z₁ d h b e c (d+1) ≤ 0 := by
  obtain ⟨r,hr,rfl⟩ := exists_nonneg_add_of_le hc
  obtain ⟨s,hs,rfl⟩ := exists_nonneg_add_of_le he
  obtain ⟨w,hw,rfl⟩ := exists_nonneg_add_of_le hb
  obtain ⟨a,ha,rfl⟩ := exists_nonneg_add_of_le hd
  unfold z₀ z₁ remn
  refine ⟨?_,?_,neg_nonneg.mp ?_,neg_nonneg.mp ?_⟩ <;> ring_nf <;> positivity

lemma bin_ratio (i h : ℕ) :
    (h+(i+1))*bin i h = (i+1)*bin (i+1) h := by
  rw [show h+(i+1) = h+i+1 by omega,bin,bin,
    show h+(i+1) = h+i+1 by omega,Nat.add_one_mul_choose_eq,mul_comm _ (i+1)]
lemma bin_ratio' (i h : ℕ) :
    (h+1)*bin i (h+1) = (i+1)*bin (i+1) h := by
  unfold bin
  rw [show h+1+i = h+(i+1) by omega,mul_comm,mul_comm (i+1),Nat.choose_succ_right_eq,
    show h+(i+1)-i=h+1 by omega]

lemma bin_one (h : ℕ) : bin 1 h = h+1 := by simp [bin]

lemma expansion (t h : ℕ) (x : ℤ) :
    let d : ℤ := t+3
    inc₀ d h (W t h) (W t (h+1)) (P t h) x =
      z₀ d h (bin t h) (bin t (h+1)) (bin (t+1) h) x ∧
    inc₁ d h (W t h) (W t (h+1)) (P t h) x =
      z₁ d h (bin t h) (bin t (h+1)) (bin (t+1) h) x := by
  dsimp only
  apply expand_inc
  · exact_mod_cast W_eq t h
  · have hu := W_eq t (h+1)
    rw [pascal] at hu
    have hu' : W t (h+1) + (3+2*(t+3)) =
        4*bin (t+1) h + (4+2*(t+3))*bin t (h+1) := by rw [hu]; ring
    exact_mod_cast hu'
  · rw [show (t:ℤ)+3-1=t+2 by ring]
    have hp : (t+2)*(P t h + (4+2*(t+3)) + (3+2*(t+3))*h) =
        (4*h+(t+2)*(4+2*(t+3)))*bin (t+1) h := by
      rw [P_eq]
      calc
        _ = 4*((t+2)*bin (t+2) h) + (t+2)*(2*(t+3))*bin (t+1) h := by ring
        _ = _ := by rw [← bin_ratio (t+1)]; ring
    exact_mod_cast hp
  · rw [show (t:ℤ)+3-2=t+1 by ring]
    exact_mod_cast bin_ratio t h
  · rw [show (t:ℤ)+3-2=t+1 by ring]
    exact_mod_cast bin_ratio' t h

lemma large_signs (t h : ℕ) (ht : 1 ≤ t) (hh : 32*(t+3)*(t+3) ≤ h) :
    let d : ℤ := t+3
    let u : ℤ := W t h
    let v : ℤ := W t (h+1)
    let p : ℤ := P t h
    0 ≤ inc₀ d h u v p (3*d+1) ∧ 0 ≤ inc₁ d h u v p (3*d+1) ∧
    inc₀ d h u v p (d+1) ≤ 0 ∧ inc₁ d h u v p (d+1) ≤ 0 := by
  dsimp only
  rw [(expansion t h _).1,(expansion t h _).2,(expansion t h _).1,(expansion t h _).2]
  have hb : h+1 ≤ bin t h := (bin_one h).symm.le.trans (bin_mono_i h ht)
  have hc : 32*(t+3)*bin t (h+1) ≤ bin (t+1) h := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t+1 by omega)
    rw [← bin_ratio',← mul_assoc]
    apply Nat.mul_le_mul_right
    rw [mul_comm (t+1)]
    exact (Nat.mul_le_mul_left _ (by omega : t+1 ≤ t+3)).trans (by omega)
  apply cert
  · omega
  · omega
  · exact_mod_cast hb
  · exact_mod_cast bin_mono t (Nat.le_succ h)
  · exact_mod_cast hc

lemma cubic_signs (h : ℕ) :
    let u : ℤ := W 0 h
    let v : ℤ := W 0 (h+1)
    let p : ℤ := P 0 h
    0 ≤ inc₀ 3 h u v p 4 ∧ 0 ≤ inc₁ 3 h u v p 4 ∧
    inc₀ 3 h u v p (-2) ≤ 0 ∧ inc₁ 3 h u v p (-2) ≤ 0 := by
  have e (x : ℤ) := expansion 0 h x
  simp only [Nat.cast_zero,zero_add,bin_zero,bin_one,Nat.cast_one,Nat.cast_add] at e
  dsimp only
  rw [(e _).1,(e _).2,(e _).1,(e _).2]
  unfold z₀ z₁ remn
  constructor
  · ring_nf; omega
  refine ⟨?_,?_,?_⟩ <;> ring_nf <;> omega
end

/-! ## Maximization and the exact samples -/

section
def peak (t n : ℕ) := (t+2)*n - if t=0 then 0 else 1

/- Twice the full area, so the half-step bound has integral coefficients. -/
def evenVal (t n h : ℕ) : ℤ :=
  8 * (((t:ℤ)+3)*n-h) * P t h
def oddVal (t n h : ℕ) : ℤ :=
  (2*(((t:ℤ)+3)*n-h)-1) * (4*(P t h:ℤ)+W t h+W t (h+1))

def offset (t n h : ℕ) : ℤ := 2*((t:ℤ)+3)*(((t:ℤ)+2)*n-h) - ((t:ℤ)+2)

lemma diffs (t n h : ℕ) :
    let q : ℤ := t+2
    q * (oddVal t n h - evenVal t n h) =
      inc₀ (t+3) h (W t h) (W t (h+1)) (P t h) (offset t n h) ∧
    q * (evenVal t n (h+1) - oddVal t n h) =
      inc₁ (t+3) h (W t h) (W t (h+1)) (P t h) (offset t n h) := by
  dsimp only [evenVal,oddVal,offset,inc₀,inc₁]
  rw [show P t (h+1) = P t h + W t (h+1) from rfl]
  push_cast
  constructor <;> ring

lemma pay_sum_bound (t h : ℕ) : P t h ≤ h * W t h := by
  induction h with
  | zero => simp [P]
  | succ h ih =>
    rw [P, Nat.succ_mul]
    exact Nat.add_le_add_right (ih.trans (Nat.mul_le_mul_left _ (W_mono t (Nat.le_succ _)))) _

lemma small_step (t n h : ℕ) (hn : 2*h+2 ≤ (t+3)*n) :
    evenVal t n h ≤ oddVal t n h ∧ oddVal t n h ≤ evenVal t n (h+1) := by
  have h1 : 2*((h:ℤ)+1) ≤ 2*(((t:ℤ)+3)*n-h)-1 := by
    have ha : 2*(h:ℤ)+2 ≤ ((t:ℤ)+3)*n := by exact_mod_cast hn
    omega
  have h2 : (W t h:ℤ) ≤ W t (h+1) := by exact_mod_cast W_mono t (Nat.le_succ h)
  have h3 : (P t h:ℤ) ≤ (h:ℤ)*W t h := by exact_mod_cast pay_sum_bound t h
  have h4 : (P t h:ℤ)+W t (h+1) ≤ ((h:ℤ)+1)*W t (h+1) := by
    rw [← Nat.cast_add,← P]
    exact_mod_cast pay_sum_bound t (h+1)
  have ha := mul_le_mul (show 2*(h:ℤ) ≤ 2*(((t:ℤ)+3)*n-h)-1 by omega)
    (show 2*(W t h:ℤ) ≤ W t h+(W t (h+1):ℤ) by omega) (by positivity) (by omega)
  have hb := mul_le_mul h1 (show 2*(W t (h+1):ℤ) ≤ 3*(W t (h+1):ℤ)-W t h by omega)
    (by positivity) (by omega)
  unfold evenVal oddVal
  rw [show P t (h+1) = P t h + W t (h+1) from rfl]
  push_cast
  constructor
  · linarith only [ha,h3]
  · linarith only [hb,h4]

lemma inc_mono {d h p u v a b : ℤ} (hu : 0 ≤ u) (hv : u ≤ v) (hab : a ≤ b) :
    inc₀ d h u v p a ≤ inc₀ d h u v p b ∧ inc₁ d h u v p a ≤ inc₁ d h u v p b := by
  unfold inc₀ inc₁
  constructor <;> gcongr <;> omega

def Track (t n h : ℕ) :=
  (h < peak t n → evenVal t n h ≤ oddVal t n h ∧ oddVal t n h ≤ evenVal t n (h+1)) ∧
  (peak t n ≤ h → evenVal t n (h+1) ≤ oddVal t n h ∧ oddVal t n h ≤ evenVal t n h)

lemma track_of_signs (t n h : ℕ) (a b : ℤ)
    (ha : h < peak t n → a ≤ offset t n h) (hb : peak t n ≤ h → offset t n h ≤ b)
    (hs :
      let d : ℤ := t+3
      let u : ℤ := W t h
      let v : ℤ := W t (h+1)
      let p : ℤ := P t h
      0 ≤ inc₀ d h u v p a ∧ 0 ≤ inc₁ d h u v p a ∧
      inc₀ d h u v p b ≤ 0 ∧ inc₁ d h u v p b ≤ 0) :
    Track t n h := by
  have hv : (W t h:ℤ) ≤ W t (h+1) := by exact_mod_cast W_mono t (Nat.le_succ h)
  have hq : 0 < (t:ℤ)+2 := by omega
  have hm := @inc_mono ((t:ℤ)+3) h (P t h) (W t h) (W t (h+1))
  obtain ⟨d₀,d₁⟩ := diffs t n h
  obtain ⟨s₀,s₁,s₂,s₃⟩ := hs
  constructor
  · intro hlt
    obtain ⟨e,f⟩ := hm (by positivity) hv (ha hlt)
    have x := s₀.trans e
    have y := s₁.trans f
    rw [← d₀] at x
    rw [← d₁] at y
    exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right x hq),
      sub_nonneg.mp (nonneg_of_mul_nonneg_right y hq)⟩
  · intro hle
    obtain ⟨e,f⟩ := hm (by positivity) hv (hb hle)
    have x := e.trans s₂
    have y := f.trans s₃
    rw [← d₀] at x
    rw [← d₁] at y
    exact ⟨sub_nonpos.mp (nonpos_of_mul_nonpos_right y hq),
      sub_nonpos.mp (nonpos_of_mul_nonpos_right x hq)⟩

lemma track (t n h : ℕ) (hn : 64*(t+3) ≤ n) : Track t n h := by
  by_cases ht : t = 0
  · subst t
    apply track_of_signs 0 n h 4 (-2) _ _ (by simpa using cubic_signs h)
    · simp [peak,offset]; omega
    · simp [peak,offset]; omega
  by_cases hh : 32*(t+3)*(t+3) ≤ h
  · apply track_of_signs t n h (3*((t:ℤ)+3)+1) ((t:ℤ)+3+1) _ _
      (large_signs t h (by omega) hh)
    · intro l
      simp only [peak,ht,if_false] at l
      have hh' : (h:ℤ)+2 ≤ ((t:ℤ)+2)*n := by
        exact_mod_cast (show h+2 ≤ (t+2)*n by omega)
      have hj := mul_le_mul_of_nonneg_left (show 2 ≤ ((t:ℤ)+2)*n-h by omega)
        (show 0 ≤ 2*((t:ℤ)+3) by positivity)
      unfold offset
      linarith only [hj]
    · intro l
      simp only [peak,ht,if_false] at l
      have hh' : ((t:ℤ)+2)*n ≤ h+1 := by
        exact_mod_cast (show (t+2)*n ≤ h+1 by omega)
      have hj := mul_le_mul_of_nonneg_left (show ((t:ℤ)+2)*n-h ≤ 1 by omega)
        (show 0 ≤ 2*((t:ℤ)+3) by positivity)
      unfold offset
      linarith only [hj]
  · have ht' : 2*h+2 ≤ (t+3)*n := by
      have aux : 2*(32*(t+3)*(t+3)) = (t+3)*(64*(t+3)) := by ring
      have := Nat.mul_le_mul_left (t+3) hn
      omega
    have htop : h < peak t n := by
      have hj : (t+3)*n + n ≤ 2*((t+2)*n) := by nlinarith
      simp only [peak,ht,if_false]
      omega
    exact ⟨fun _ => small_step t n h ht',fun hx => by omega⟩

lemma even_le (t n h : ℕ) (hn : 64*(t+3) ≤ n) :
    evenVal t n h ≤ evenVal t n (peak t n) := by
  rcases le_total h (peak t n) with hl|hl
  · have aux (i j : ℕ) (hij : i ≤ j) (hj : j ≤ peak t n) :
        evenVal t n i ≤ evenVal t n j := by
      induction j, hij using Nat.le_induction with
      | base => exact le_rfl
      | succ j _ ih =>
        obtain ⟨a,b⟩ := (track t n j hn).1 hj
        exact (ih (by omega)).trans (a.trans b)
    exact aux _ _ hl le_rfl
  · induction h, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ h hl ih =>
      obtain ⟨a,b⟩ := (track t n h hn).2 hl
      exact (a.trans b).trans ih

lemma odd_le (t n h : ℕ) (hn : 64*(t+3) ≤ n) :
    oddVal t n h ≤ evenVal t n (peak t n) := by
  rcases lt_or_ge h (peak t n) with hl|hl
  · exact ((track t n h hn).1 hl).2.trans (even_le t n (h+1) hn)
  · exact ((track t n h hn).2 hl).2.trans (even_le t n h hn)

lemma best_upper (t n : ℕ) (hn : 64*(t+3) ≤ n) :
    2*(dehn (R t) (4*(t+3)*n):ℤ) ≤ evenVal t n (peak t n) := by
  obtain ⟨A,h,⟨hl,ha⟩|⟨hl,ha⟩⟩ := envelope t (4*(t+3)*n)
  · apply le_trans _ (even_le t n h hn)
    have hl' : (A:ℤ)+4*h ≤ 4*((t:ℤ)+3)*n := by exact_mod_cast hl
    have ha' : (dehn (R t) (4*(t+3)*n):ℤ) ≤ (A:ℤ)*P t h := by exact_mod_cast ha
    unfold evenVal
    linarith only [ha',mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α:=ℤ) (P t h))]
  · apply le_trans _ (odd_le t n h hn)
    have hl' : (A:ℤ)+4*h+2 ≤ 4*((t:ℤ)+3)*n := by exact_mod_cast hl
    have ha' : 4*(dehn (R t) (4*(t+3)*n):ℤ) ≤
        (A:ℤ)*(4*(P t h:ℤ)+W t h+W t (h+1)) := by exact_mod_cast ha
    unfold oddVal
    linarith only [ha',mul_le_mul_of_nonneg_right hl'
      (show 0 ≤ 4*(P t h:ℤ)+W t h+W t (h+1) by positivity)]

lemma peak_le (t n : ℕ) : peak t n ≤ (t+3)*n :=
  (Nat.sub_le _ _).trans (Nat.mul_le_mul_right n (by omega : t+2 ≤ t+3))

lemma exact_sample (t n : ℕ) (hn : 64*(t+3) ≤ n) :
    dehn (R t) (4*(t+3)*n) = 4*((t+3)*n - peak t n)*P t (peak t n) := by
  apply le_antisymm
  · have hu := best_upper t n hn
    unfold evenVal at hu
    have he : ((t:ℤ)+3)*n - peak t n = (((t+3)*n - peak t n : ℕ):ℤ) := by
      rw [Nat.cast_sub (peak_le t n)]; push_cast; rfl
    rw [he,show (8:ℤ) = 2*4 by decide,mul_assoc 2,mul_assoc 2] at hu
    exact_mod_cast (le_of_mul_le_mul_left hu (by decide : (0:ℤ)<2))
  · have e := witness t (peak t n) (2*((t+3)*n-peak t n))
    rw [← mul_assoc 2 2,show 4*peak t n+2*2*((t+3)*n-peak t n) = 4*(t+3)*n by
      rw [mul_assoc 4 (t+3) n]; have := peak_le t n; omega] at e
    exact e
end

/-! ## Growth and forward differences -/

section
/- For the lower growth bound no sign comparison is needed. -/
lemma bin_lower (i h : ℕ) : h^i ≤ i.factorial * bin i h := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,Nat.factorial_succ,mul_comm (i+1),mul_assoc,← bin_ratio]
    calc
      _ ≤ (i.factorial * bin i h) * h := Nat.mul_le_mul_right _ ih
      _ = i.factorial * (h * bin i h) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

lemma P_lower (t h : ℕ) : bin (t+2) h ≤ P t h + 1 := by
  induction h with
  | zero => simp [P]
  | succ h ih =>
    rw [pascal,P]
    change bin (t+1+1) h ≤ P t h + 1 at ih
    have := bin_le_W (le_refl (t+1)) (h+1)
    omega

lemma lower_growth (t : ℕ) :
    Dominated (fun n => n^(t+3)) (dehn (R t)) := by
  let C := (t+2).factorial + 6
  refine ⟨C,by unfold C; omega,fun n => ?_⟩
  by_cases hn : n = 0
  · subst n; simp
  have hh : 1 ≤ P t n := by
    have : P t 1 = W t 1 := by simp [P]
    exact (W_pos t 1).trans (this.ge.trans (P_mono t (by omega)))
  have hi : bin (t+2) n ≤ 2 * P t n := (P_lower t n).trans (by omega)
  have hj : 4*n+2*n ≤ C*n+C := by
    have := Nat.mul_le_mul_right n (by unfold C; omega : 6 ≤ C)
    omega
  calc
    n^(t+3) = n^(t+2)*n := pow_succ _ _
    _ ≤ ((t+2).factorial*bin (t+2) n)*n := Nat.mul_le_mul_right _ (bin_lower _ _)
    _ ≤ (C*(2*P t n))*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by unfold C; omega) hi)
    _ = C*(2*n*P t n) := by ring
    _ ≤ C*dehn (R t) (C*n+C) := Nat.mul_le_mul_left _
      ((witness t n n).trans (monotone_dehn _ hj))
    _ ≤ _ := by omega

open Polynomial Filter
def binPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | i+1 => binPoly i * (Polynomial.X + C ((i:ℚ)+1)) * C (1/((i:ℚ)+1))

lemma eval_binPoly (i h : ℕ) : (binPoly i).eval (h:ℚ) = bin i h := by
  induction i with
  | zero => simp [binPoly]
  | succ i ih =>
    rw [binPoly,eval_mul,eval_mul,eval_C,eval_add,eval_X,eval_C,ih]
    have hh : ((h:ℚ)+(i+1)) * bin i h = ((i:ℚ)+1)*bin (i+1) h := by
      exact_mod_cast bin_ratio i h
    field_simp
    linarith

lemma binPoly_data (i : ℕ) :
    (binPoly i).natDegree = i ∧ (binPoly i).leadingCoeff = 1 / (i.factorial : ℚ) := by
  induction i with
  | zero => simp [binPoly]
  | succ i ih =>
    have hi : binPoly i ≠ 0 := by
      intro e
      have eq := ih.2
      rw [e,leadingCoeff_zero] at eq
      exact (by positivity : 0 < 1 / (i.factorial:ℚ)).ne eq
    have hq : (C ((i:ℚ)+1)).natDegree < (Polynomial.X : Polynomial ℚ).natDegree := by rw [natDegree_C,natDegree_X]; decide
    have hd := natDegree_add_eq_left_of_natDegree_lt hq
    have hn : (Polynomial.X + C ((i:ℚ)+1)) ≠ 0 :=
      ne_zero_of_natDegree_gt (show 0 < _ by rw [hd,natDegree_X]; decide)
    rw [binPoly]
    constructor
    · rw [natDegree_mul_C (by positivity),natDegree_mul hi hn,hd,natDegree_X,ih.1]
    · rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,ih.2,
        leadingCoeff_add_of_degree_lt' (degree_lt_degree hq),leadingCoeff_X,Nat.factorial_succ]
      push_cast
      field_simp

def pPoly (t : ℕ) : Polynomial ℚ :=
  C 4 * binPoly (t+2) + C (2*((t:ℚ)+3)) * binPoly (t+1) -
    (C (4+2*((t:ℚ)+3)) + C (3+2*((t:ℚ)+3))*Polynomial.X)

lemma eval_pPoly (t h : ℕ) : (pPoly t).eval (h:ℚ) = P t h := by
  simp only [pPoly,eval_sub,eval_add,eval_mul,eval_C,eval_X,eval_binPoly]
  have hh := congrArg (fun n : ℕ => (n:ℚ)) (P_eq t h)
  push_cast at hh
  linarith only [hh]

lemma pPoly_data (t : ℕ) :
    (pPoly t).natDegree = t+2 ∧ (pPoly t).leadingCoeff = 4 / ((t+2).factorial : ℚ) := by
  have h : (C (2*((t:ℚ)+3)) * binPoly (t+1)).natDegree <
      (C 4 * binPoly (t+2)).natDegree := by
    rw [natDegree_C_mul (by positivity),natDegree_C_mul (by norm_num),
        (binPoly_data _).1,(binPoly_data _).1]
    omega
  have h' : (C (4+2*((t:ℚ)+3)) + C (3+2*((t:ℚ)+3))*Polynomial.X).natDegree <
      (C 4 * binPoly (t+2) + C (2*((t:ℚ)+3)) * binPoly (t+1)).natDegree := by
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    rw [natDegree_C,natDegree_C_mul_X _ (by positivity),
      natDegree_add_eq_left_of_natDegree_lt h,natDegree_C_mul (by norm_num),(binPoly_data _).1]
    omega
  unfold pPoly
  constructor
  · rw [natDegree_sub_eq_left_of_natDegree_lt h',natDegree_add_eq_left_of_natDegree_lt h,
      natDegree_C_mul (by norm_num),(binPoly_data _).1]
  · rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree h'),
      leadingCoeff_add_of_degree_lt' (degree_lt_degree h),leadingCoeff_mul,leadingCoeff_C,
      (binPoly_data _).2]
    ring

def shift (t : ℕ) : ℕ := if t=0 then 0 else 1
def argPoly (t : ℕ) : Polynomial ℚ := C ((t:ℚ)+2)*Polynomial.X - C (shift t : ℚ)
def sample (t : ℕ) : Polynomial ℚ :=
  C 4 * ((Polynomial.X + C (shift t : ℚ)) * (pPoly t).comp (argPoly t))

lemma sample_data (t : ℕ) : (sample t).natDegree = t+3 ∧
    (sample t).leadingCoeff * ((t+3).factorial:ℚ) =
      16*((t:ℚ)+3)*((t:ℚ)+2)^(t+2) := by
  have ha : (C (shift t : ℚ)).natDegree < (C ((t:ℚ)+2)*Polynomial.X).natDegree := by
    rw [natDegree_C,natDegree_C_mul_X _ (by positivity)]; decide
  have hb : (C (shift t : ℚ)).natDegree < (Polynomial.X : Polynomial ℚ).natDegree := by simp
  have hd : (argPoly t).natDegree = 1 := by
    rw [argPoly,natDegree_sub_eq_left_of_natDegree_lt ha,natDegree_C_mul_X _ (by positivity)]
  have hl : (argPoly t).leadingCoeff = (t:ℚ)+2 := by
    rw [argPoly,leadingCoeff_sub_of_degree_lt (degree_lt_degree ha),leadingCoeff_mul,
      leadingCoeff_C,leadingCoeff_X,mul_one]
  have hx : (Polynomial.X + C (shift t:ℚ)).natDegree = 1 := by
    rw [natDegree_add_eq_left_of_natDegree_lt hb,natDegree_X]
  have hc : ((pPoly t).comp (argPoly t)).natDegree = t+2 := by
    rw [natDegree_comp,hd,(pPoly_data _).1,mul_one]
  unfold sample
  constructor
  · rw [natDegree_C_mul (by norm_num),natDegree_mul
        (ne_zero_of_natDegree_gt (show 0 < _ by rw [hx]; decide))
        (ne_zero_of_natDegree_gt (show 0 < _ by rw [hc]; omega)),hx,hc]
    omega
  · rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,
      leadingCoeff_add_of_degree_lt' (degree_lt_degree hb),leadingCoeff_X,
      leadingCoeff_comp (by omega : (argPoly t).natDegree ≠ 0),hl,(pPoly_data _).1,
      (pPoly_data _).2,Nat.factorial_succ (t+2)]
    push_cast
    have hf : ((t+2).factorial:ℚ) ≠ 0 := by positivity
    field_simp
    ring

lemma sample_eq (t n : ℕ) (hn : 64*(t+3) ≤ n) :
    (dehn (R t) (4*(t+3)*n) : ℚ) = (sample t).eval (n:ℚ) := by
  have hs : shift t ≤ (t+2)*n := by
    have := Nat.le_mul_of_pos_left n (by omega : 0 < t+2)
    unfold shift; split <;> omega
  have hk : (peak t n:ℚ) = ((t:ℚ)+2)*n-shift t := by
    change (((t+2)*n-shift t:ℕ):ℚ) = _
    rw [Nat.cast_sub hs]; push_cast; rfl
  have hm : (t+3)*n - peak t n = n+shift t := by
    change (t+3)*n - ((t+2)*n-shift t) = _
    rw [show (t+3)*n=(t+2)*n+n by ring]
    omega
  rw [exact_sample t n hn,hm,sample,eval_mul,eval_mul,eval_add,eval_X,eval_C,eval_C,
    eval_comp,argPoly,eval_sub,eval_mul,eval_C,eval_X,eval_C,← hk,eval_pPoly]
  push_cast
  ring

open Filter
def sampled (t n : ℕ) : ℤ := dehn (R t) (4*(t+3)*n)

lemma differences (t n : ℕ) (hn : 64*(t+3) ≤ n) :
    (fwdDiff (1:ℕ))^[t+3] (sampled t) n = 16*((t:ℤ)+3)*((t:ℤ)+2)^(t+2) := by
  have hq (m : ℕ) (hm : 64*(t+3) ≤ m) :
      (sampled t m:ℚ) = (sample t).eval (m:ℚ) := by
    simpa only [sampled,Int.cast_natCast] using sample_eq t m hm
  have e : (↑((fwdDiff (1:ℕ))^[t+3] (sampled t) n : ℤ):ℚ) =
      (sample t).leadingCoeff * ((t+3).factorial:ℚ) := by
    rw [← diff_cast,diff_local hq (t+3) n hn,
      diff_restrict (t+3) (fun x => (sample t).eval x),
      ← (sample_data t).1,(sample t).fwdDiff_iter_degree_eq_factorial,
      Pi.smul_apply,Pi.natCast_apply,smul_eq_mul]
  apply Int.cast_injective (α := ℚ)
  rw [e,(sample_data t).2]
  push_cast
  rfl

lemma model (t : ℕ) :
    Equivalent (dehn (R t)) (fun n => n^(t+3)) := by
  refine ⟨eventual_upper (L:=4*(t+3)) (by positivity) (monotone_dehn _)
    (sample_data t).1.le ?_, lower_growth t⟩
  exact eventually_atTop.mpr ⟨64*(t+3),sample_eq t⟩
end

end Triangular
end

theorem OMA.solution : OMA.R_mo_223636_R1.H1 := by
  intro d hd _
  obtain ⟨t,rfl⟩ : ∃ t, d = t+3 := ⟨d-3,by omega⟩
  refine ⟨t+4,Triangular.rules t,Triangular.model t,4*(t+3),by positivity,
    64*(t+3),Or.inl ?_⟩
  intro i j hi hij
  exact le_of_eq ((Triangular.differences t i hi).trans
    (Triangular.differences t j (hi.trans hij)).symm)
