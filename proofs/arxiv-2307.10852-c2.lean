import OMAStatements.S_arxiv_2307_10852_c2
import Mathlib

open OMA.S_arxiv_2307_10852_c2
open scoped Pointwise

namespace FerroniExample

abbrev B := Fin 4
abbrev F := Bool × Fin 3
abbrev E := Lattice B F

/-- The six interval lengths in Ferroni's Cayley polytope, arXiv:2609.10513,
Section 5, with s = 1000. The base simplex coordinates sum to the dilation. -/
def cap (k : ℕ) (b : B → ℕ) (i : F) :=
  k + 1000 * (b i.2.succ + if i.1 then b 0 else 0)

def slice (k : ℕ) : Set E :=
  {x | (∑ j, x.1 j) = k ∧ ∀ i, x.2 i ≤ cap k x.1 i}

private theorem cap_add (k l : ℕ) (b c : B → ℕ) (i : F) :
    cap (k+l) (b+c) i = cap k b i + cap l c i := by
  rcases i with ⟨u, j⟩
  cases u <;> simp [cap] <;> omega

private theorem add_mem {k l : ℕ} {x y : E}
    (hx : x ∈ slice k) (hy : y ∈ slice l) : x+y ∈ slice (k+l) := by
  constructor
  · simpa [Finset.sum_add_distrib, hx.1, hy.1]
  · intro i
    change x.2 i + y.2 i ≤ cap (k+l) (x.1+y.1) i
    rw [cap_add]
    exact Nat.add_le_add (hx.2 i) (hy.2 i)

private theorem split {k : ℕ} {x : E} (hx : x ∈ slice (k+1)) :
    ∃ a ∈ slice k, ∃ b ∈ slice 1, a+b=x := by
  have hs := hx.1
  obtain ⟨j, hj⟩ : ∃ j, 0 < x.1 j := by
    by_contra! h
    have hz : x.1 = 0 := funext (fun i => Nat.eq_zero_of_le_zero (h i))
    simp [hz] at hs
  let e : B → ℕ := fun i => if j=i then 1 else 0
  let c := x.1 - e
  have he : ∀ i, e i ≤ x.1 i := by grind
  have hce : c+e=x.1 := funext (fun i => Nat.sub_add_cancel (he i))
  have h1 : ∑ i, e i = 1 := by simp [e]
  have hk : ∑ i, c i = k := by
    have hh := congrArg (fun b : B → ℕ => ∑ i, b i) hce
    simp only [Pi.add_apply, Finset.sum_add_distrib] at hh
    omega
  let f : F → ℕ := fun i => min (x.2 i) (cap 1 e i)
  refine ⟨(c,x.2-f), ⟨hk, ?_⟩, (e,f), ⟨h1, fun i => min_le_right _ _⟩, ?_⟩
  · intro i
    have hi := hx.2 i
    rw [←hce, cap_add] at hi
    change x.2 i - min (x.2 i) (cap 1 e i) ≤ cap k c i
    omega
  · aesop

private theorem layers (k : ℕ) : sums (slice 1) k = slice k := by
  induction k with
  | zero =>
    ext x
    change x=0 ↔ _
    constructor
    · rintro rfl; simp [slice,cap]
    · intro hx
      have hs := hx.1
      have h0 : x.1 = 0 := by aesop
      apply Prod.ext h0
      funext i
      have h := hx.2 i
      simpa [h0, cap] using h
  | succ k ih =>
    rw [sums, ih]
    exact Set.ext (fun _ => ⟨fun ⟨_,ha,_,hb,hab⟩ => hab ▸ add_mem ha hb, split⟩)

/- Adapted from lefttosolve2/open-math-agents PR 65809 (parent proof).
We verify the real convex hull description directly. -/
abbrev R := (B → ℝ) × (F → ℝ)

def region : Set R := {x | ∑ j, x.1 j = 1 ∧ ∀ i : F,
    x.2 i ≤ 1 + 1000 * (x.1 i.2.succ + if i.1 then x.1 0 else 0)}

private theorem upper : polytope (slice 1) ⊆ region := by
  apply convexHull_min
  · rintro _ ⟨x,hx,rfl⟩
    constructor
    · simp only [embed]
      exact_mod_cast hx.1
    · intro i
      have hi := hx.2 i
      cases h : i.1 <;> simp [embed, cap, h] at hi ⊢ <;> exact_mod_cast hi
  · intro x hx y hy a b ha hb hab
    constructor
    · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hx.1, hy.1, mul_one]
      exact hab
    · intro i
      have h := add_le_add (mul_le_mul_of_nonneg_left (hx.2 i) ha)
        (mul_le_mul_of_nonneg_left (hy.2 i) hb)
      cases e : i.1 <;> simp [e] at h ⊢ <;> linarith

private theorem lower (k : ℕ) : slice k ⊆ points (slice 1) k := by
  induction k with
  | zero =>
    intro x hx
    rw [← layers, sums] at hx
    obtain rfl : x = 0 := hx
    let v : E := (fun i => if i=0 then 1 else 0, 0)
    have hv : v ∈ slice 1 := ⟨by simp [v], fun _ => Nat.zero_le _⟩
    exact ⟨embed v, subset_convexHull ℝ _ ⟨v,hv,rfl⟩, by ext <;> simp [embed]⟩
  | succ k ih =>
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := split hx
    obtain ⟨y,hy,he⟩ := ih hu
    have h : embed v ∈ polytope (slice 1) := subset_convexHull ℝ _ ⟨v,hv,rfl⟩
    have hd : (k : ℝ) + 1 ≠ 0 := by positivity
    refine ⟨_, convex_convexHull ℝ _ hy h (a := (k : ℝ) / (k+1))
      (b := 1 / ((k : ℝ)+1)) (by positivity) (by positivity)
      (by rw [← add_div, div_self hd]), ?_⟩
    rw [Nat.cast_succ, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hd,
      mul_div_cancel₀ _ hd, one_smul, he]
    ext <;> simp [embed]

private theorem actual (k : ℕ) : points (slice 1) k = slice k := by
  refine Set.Subset.antisymm ?_ (lower k)
  rintro x ⟨y,hy,he⟩
  have h := upper hy
  have hb (j : B) : (k : ℝ) * y.1 j = x.1 j :=
    congrArg (fun z : R => z.1 j) he
  have hf (i : F) : (k : ℝ) * y.2 i = x.2 i :=
    congrArg (fun z : R => z.2 i) he
  constructor
  · have hs : ∑ j, (x.1 j : ℝ) = k := by
      simp_rw [← hb]
      rw [← Finset.mul_sum, h.1, mul_one]
    exact_mod_cast hs
  · intro i
    have hi := mul_le_mul_of_nonneg_left (h.2 i) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    rw [hf] at hi
    suffices (x.2 i : ℝ) ≤ (cap k x.1 i : ℝ) by exact_mod_cast this
    cases e : i.1 <;> simp [cap,e] at hi ⊢ <;> simp only [← hb] <;> linarith

abbrev Base (k : ℕ) := {b : B → Fin (k+1) // (∑ i, (b i : ℕ)) = k}
def baseNat {k : ℕ} (b : Base k) (i : B) : ℕ := b.val i
abbrev Code (k : ℕ) := (b : Base k) × ((i : F) → Fin (cap k (baseNat b) i + 1))

private def encode (k : ℕ) : slice k ≃ Code k where
  toFun u := by
    have hb (i : B) : u.val.1 i ≤ k := by
      have h := Finset.single_le_sum (f := u.val.1) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      exact h.trans_eq u.property.1
    exact ⟨⟨fun i => ⟨_, Nat.lt_succ_of_le (hb i)⟩, u.property.1⟩,
      fun i => ⟨_, Nat.lt_succ_of_le (u.property.2 i)⟩⟩
  invFun v := ⟨(baseNat v.1, fun i => v.2 i), v.1.property,
    fun i => Nat.le_of_lt_succ (v.2 i).isLt⟩
  left_inv _ := rfl
  right_inv v := by rcases v with ⟨⟨b,hb⟩,f⟩; rfl

private theorem count (k : ℕ) : (slice k).ncard =
    ∑ b : Base k, ∏ i : F, (cap k (baseNat b) i + 1) := by
  change Nat.card (slice k) = _
  rw [Nat.card_congr (encode k), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [Fintype.card_pi]

end FerroniExample

open FerroniExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2307_10852_c2.main) := by
  intro h
  have hn : (slice 1).Nonempty := by
    refine ⟨(fun i => if i=0 then 1 else 0, 0), ?_, fun i => Nat.zero_le _⟩
    simp
  have hf : (slice 1).Finite := by
    exact Set.finite_coe_iff.mp (Finite.of_equiv (Code 1) (encode 1).symm)
  have hh := h B F (slice 1) hn hf (fun k => by rw [actual, actual, layers]) 1
  simp only [actual, count] at hh
  revert hh
  decide +kernel
