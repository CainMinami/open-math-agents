import OMAStatements.S_mo_462730_c2

namespace OMA.S_mo_462730_c2
open Matrix
noncomputable section
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

def avg (n : ℕ) : Mat n →ₗ[ℂ] ℂ :=
  (trace (1 : Mat n))⁻¹ • traceLinearMap _ ℂ ℂ

lemma nz : trace (1 : Mat n) ≠ 0 := by
  simp only [trace_one, Fintype.card_fin]
  exact_mod_cast Nat.succ_ne_zero n

lemma splitSl (X : Mat n) : sl (X - avg n X • (1 : Mat n)) := by
  rw [sl, trace_sub, trace_smul, smul_eq_mul]
  change trace X - ((trace (1 : Mat n))⁻¹ * trace X) * trace 1 = 0
  rw [mul_comm _ (trace 1), ← mul_assoc, mul_inv_cancel₀ nz, one_mul, sub_self]

lemma scalar [FiniteDimensional ℂ V] [Nontrivial V] {f : Action n V}
    (hf : Irrep gl f) : ∃ c : ℂ, f 1 = c • 1 := by
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (f 1)
  have H := hf.2 ((f 1).eigenspace c) (by
    intro X _ v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have e := hf.1 1 X trivial trivial
    rw [one_mul, mul_one, sub_self, map_zero, eq_comm, sub_eq_zero] at e
    change (f 1 * f X) v = _
    rw [e, Module.End.mul_apply, hv, map_smul])
  have ht := H.resolve_left hc
  refine ⟨c, LinearMap.ext fun v => Module.End.mem_eigenspace_iff.mp ?_⟩
  rw [ht]
  exact Submodule.mem_top

lemma commSub {A : Type} [Ring A] [Algebra ℂ A] (x y : A) (a b : ℂ) :
    (x - a • (1 : A)) * (y - b • (1 : A)) -
    (y - b • (1 : A)) * (x - a • (1 : A)) = x * y - y * x := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_sub, smul_smul, mul_comm b a]
  abel

lemma classify [FiniteDimensional ℂ V] [Nontrivial V] (f : Action n V) :
    Irrep gl f ↔ Irrep sl f ∧ ∃ c : ℂ, f 1 = c • 1 := by
  constructor
  · intro hf
    obtain ⟨c,hc⟩ := scalar hf
    refine ⟨⟨fun X Y _ _ => hf.1 X Y trivial trivial, ?_⟩, c, hc⟩
    intro W hW
    apply hf.2 W
    intro X _ v hv
    have h := hW _ (splitSl X) v hv
    rw [map_sub, map_smul, hc, LinearMap.sub_apply, LinearMap.smul_apply] at h
    exact (W.sub_mem_iff_left (W.smul_mem _ (W.smul_mem c hv))).mp h
  · rintro ⟨hf,c,hc⟩
    refine ⟨?_, fun W hW => hf.2 W (fun X _ => hW X trivial)⟩
    intro X Y _ _
    have h := hf.1 _ _ (splitSl X) (splitSl Y)
    rw [commSub, map_sub f X, map_sub f Y, map_smul, map_smul, hc,
      smul_smul, smul_smul, commSub] at h
    exact h

lemma extendRep [FiniteDimensional ℂ V] [Nontrivial V] (f : Action n V)
    (hf : Irrep sl f) (c : ℂ) :
    ∃! g : Action n V, Irrep gl g ∧ g 1 = c • 1 ∧ ∀ X, sl X → g X = f X := by
  let g : Action n V := f + (avg n).smulRight (c • 1 - f 1)
  have hg : ∀ X, sl X → g X = f X := by
    intro X hX
    change f X + ((trace (1 : Mat n))⁻¹ * trace X) • _ = _
    rw [show trace X = 0 from hX, mul_zero, zero_smul, add_zero]
  have h1 : g 1 = c • 1 := by
    change f 1 + ((trace (1 : Mat n))⁻¹ * trace (1 : Mat n)) • _ = _
    rw [inv_mul_cancel₀ nz, one_smul, add_sub_cancel]
  refine ⟨g, ⟨(classify g).mpr ⟨⟨?_, ?_⟩, c, h1⟩, h1, hg⟩, ?_⟩
  · intro X Y hx hy
    rw [hg _ (by rw [sl, trace_sub, trace_mul_comm, sub_self]), hg X hx, hg Y hy]
    exact hf.1 X Y hx hy
  · intro W hW
    apply hf.2 W
    intro X hx
    rw [← hg X hx]
    exact hW X hx
  · rintro u ⟨_,hu,hs⟩
    apply LinearMap.ext
    intro X
    have h := (hs _ (splitSl X)).trans (hg _ (splitSl X)).symm
    rw [map_sub, map_sub, map_smul, map_smul, hu, h1] at h
    exact sub_left_inj.mp h

variable {B : Type} {G : Strings n B}

lemma total (w : Wt n) (i : Fin n) : ∑ j, (w - root i) j = ∑ j, w j := by
  simp [Pi.sub_apply, root, Finset.sum_sub_distrib]

lemma determined {a b w : Wt n} (ha : Same a w) (hb : Same b w)
    (h : ∑ j, a j = ∑ j, b j) : a = b := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  simp only [hk, hl, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    add_right_inj] at h
  have e : k = l := mul_left_cancel₀ (by simp; omega : (↑(Finset.univ : Finset (Fin (n+1))).card : ℤ) ≠ 0) h
  funext j
  rw [hk, hl, e]

lemma shift {u v : B → Wt n} (hu : Crystal G Eq u) (hv : Crystal G Eq v)
    (k : ℤ) (h : ∀ j, u G.top j = v G.top j + k) :
    ∀ x j, u x j = v x j + k := by
  refine G.generated (fun x => ∀ j, u x j = v x j + k) h ?_
  intro i x y edge hx j
  rw [hu.2 i x y edge, hv.2 i x y edge, Pi.sub_apply, Pi.sub_apply, hx]
  ring


lemma highestIff (f : Action n V) (μ : Fin (n+1) → ℂ) (v : V) :
    Highest gl f μ v ↔ Highest sl f μ v ∧ f 1 v = (∑ i, μ i) • v := by
  constructor
  · rintro ⟨hv,hx,hd⟩
    refine ⟨⟨hv,hx,fun d _ => hd d trivial⟩, ?_⟩
    simpa only [diagonal_one, mul_one] using hd (fun _ => 1) trivial
  · rintro ⟨⟨hv,hx,hd⟩,h1⟩
    refine ⟨hv,hx,?_⟩
    intro d _
    let a := avg n (diagonal d)
    have he : diagonal (fun i => d i - a) = diagonal d - a • (1 : Mat n) := by
      rw [← diagonal_sub]
      have e : diagonal (fun _ : Fin (n+1) => a) = a • (1 : Mat n) := by
        have ha : (fun _ : Fin (n+1) => a) = a • (fun _ : Fin (n+1) => (1 : ℂ)) := by
          funext i
          exact (mul_one a).symm
        rw [ha, diagonal_smul, diagonal_one]
      rw [e]
    have h := hd (fun i => d i - a) (by rw [he]; exact splitSl _)
    rw [he, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1,
      smul_smul] at h
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_smul,
      mul_comm a (∑ i, μ i)] at h
    exact sub_left_inj.mp h

lemma liftWeights {w : B → Wt n} (hw : Crystal G Same w) (m : Wt n)
    (hm : Same m (w G.top)) :
    ∃! u, Crystal G Eq u ∧ u G.top = m ∧ ∀ x, Same (u x) (w x) := by
  have push : ∀ i x y, G.edge i x y → ∀ a, Same a (w x) →
      Same (a - root i) (w y) := by
    intro i x y he a ha
    obtain ⟨k,hk⟩ := ha
    obtain ⟨l,hl⟩ := hw.2 i x y he
    refine ⟨k-l, fun j => ?_⟩
    rw [hl, Pi.sub_apply, Pi.sub_apply, hk]
    ring
  have ex : ∀ x, ∃ a, Same a (w x) ∧ ∑ j, a j = ∑ j, m j := by
    refine G.generated (fun x => ∃ a, Same a (w x) ∧ ∑ j, a j = ∑ j, m j)
      ⟨m,hm,rfl⟩ ?_
    rintro i x y he ⟨a,ha,hs⟩
    exact ⟨_,push i x y he a ha,(total a i).trans hs⟩
  choose u hu hs using ex
  have ht : u G.top = m := determined (hu _) hm (hs _)
  have hc : Crystal G Eq u := by
    constructor
    · intro i x
      obtain ⟨k,hk⟩ := hu x
      rw [hw.1 i x, hk, hk, add_sub_add_right_eq_sub]
    · intro i x y he
      apply determined (hu y) (push i x y he _ (hu x))
      rw [total, hs, hs]
  refine ⟨u,⟨hc,ht,hu⟩,?_⟩
  rintro v ⟨hv,htv,_⟩
  funext x j
  simpa using shift hv hc 0 (by simp [htv, ht]) x j
end
end OMA.S_mo_462730_c2

open OMA.S_mo_462730_c2

theorem OMA.solution : type_of% @OMA.S_mo_462730_c2.main := by
  intro n
  constructor
  · intro V _ _ _ _
    exact ⟨classify, extendRep, highestIff⟩
  · intro B G
    refine ⟨?_, fun _ hw => liftWeights hw, ?_⟩
    · intro w hw
      refine ⟨hw.1, ?_⟩
      intro i x y he
      exact ⟨0, fun j => by rw [hw.2 i x y he, add_zero]⟩
    · intro u v hu hv
      constructor
      · rintro ⟨k,hk⟩
        exact ⟨k,shift hu hv k hk⟩
      · rintro ⟨k,hk⟩
        exact ⟨k,hk G.top⟩
