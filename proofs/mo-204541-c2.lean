import OMAStatements.S_mo_204541_c2
/- 
Adapted into one file from mathlib4 Archive/Sensitivity.lean and
https://github.com/SamuelSchlesinger/sensitivity-conjecture (9d2cff4),
with imports removed and compatibility edits. Both under Apache 2.0.
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright {yyyy} {name of copyright owner}

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
/-
Copyright (c) 2019 Reid Barton, Johan Commelin, Jesse Michael Han, Chris Hughes, Robert Y. Lewis,
Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Reid Barton, Johan Commelin, Jesse Michael Han, Chris Hughes, Robert Y. Lewis,
  Patrick Massot
-/


/-!
# Huang's sensitivity theorem

A formalization of Hao Huang's sensitivity theorem: in the hypercube of
dimension n ≥ 1, if one colors more than half the vertices then at least one
vertex has at least √n colored neighbors.

A fun summer collaboration by
Reid Barton, Johan Commelin, Jesse Michael Han, Chris Hughes, Robert Y. Lewis, and Patrick Massot,
based on Don Knuth's account of the story
({url}`https://www.cs.stanford.edu/~knuth/papers/huang.pdf`),
using the Lean theorem prover ({url}`https://leanprover.github.io/`),
by Leonardo de Moura at Microsoft Research, and his collaborators
({url}`https://leanprover.github.io/people/`),
and using Lean's user maintained mathematics library
({url}`https://github.com/leanprover-community/mathlib`).

The project was developed at {url}`https://github.com/leanprover-community/lean-sensitivity` and is now
archived at {url}`https://github.com/leanprover-community/mathlib/blob/master/archive/sensitivity.lean`
-/

namespace Sensitivity

/-! The next two lines assert we do not want to give a constructive proof,
but rather use classical logic. -/
noncomputable section


open Finset Fintype Function LinearMap Module.DualBases

/-!
## The hypercube

Notations:

* `ℕ` denotes natural numbers (including zero).
* `Fin n` = `{0, ⋯, n - 1}`.
* `Bool` = `{true, false}`.
-/

/-- The hypercube in dimension `n`. -/
abbrev Q (n : ℕ) :=
  Fin n → Bool

/-- The projection from `Q n.succ` to `Q n` forgetting the first value
(i.e. the image of zero). -/
def π {n : ℕ} : Q n.succ → Q n := fun p => p ∘ Fin.succ

namespace Q

theorem ext {n} {f g : Q n} (h : ∀ x, f x = g x) : f = g := funext h

/-! `n` will always denote a natural number. -/

variable (n : ℕ)

/-- `Q 0` has a unique element. -/
instance : Unique (Q 0) :=
  ⟨⟨fun _ => true⟩, by intro; ext x; fin_cases x⟩

/-- `Q n` has 2^n elements. -/
theorem card : card (Q n) = 2 ^ n := by simp

/-! Until the end of this namespace, `n` will be an implicit argument (still
a natural number). -/

variable {n}

theorem succ_n_eq (p q : Q n.succ) : p = q ↔ p 0 = q 0 ∧ π p = π q := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h₀, h⟩
    ext x
    by_cases hx : x = 0
    · rwa [hx]
    · rw [← Fin.succ_pred x hx]
      exact congr($h (Fin.pred x hx))

/-- The adjacency relation defining the graph structure on `Q n`:
`p.adjacent q` if there is an edge from `p` to `q` in `Q n`. -/
def adjacent {n : ℕ} (p : Q n) : Set (Q n) := { q | ∃! i, p i ≠ q i }

/-- In `Q 0`, no two vertices are adjacent. -/
theorem not_adjacent_zero (p q : Q 0) : q ∉ p.adjacent := by rintro ⟨v, -⟩; apply finZeroElim v

/-- If `p` and `q` in `Q n.succ` have different values at zero then they are adjacent
iff their projections to `Q n` are equal. -/
theorem adj_iff_proj_eq {p q : Q n.succ} (h₀ : p 0 ≠ q 0) : q ∈ p.adjacent ↔ π p = π q := by
  constructor
  · rintro ⟨i, -, h_uni⟩
    ext x; by_contra hx
    apply Fin.succ_ne_zero x
    rw [h_uni _ hx, h_uni _ h₀]
  · intro heq
    use 0, h₀
    intro y hy
    contrapose! hy
    rw [← Fin.succ_pred _ hy]
    apply congr_fun heq

/-- If `p` and `q` in `Q n.succ` have the same value at zero then they are adjacent
iff their projections to `Q n` are adjacent. -/
theorem adj_iff_proj_adj {p q : Q n.succ} (h₀ : p 0 = q 0) :
    q ∈ p.adjacent ↔ π q ∈ (π p).adjacent := by
  constructor
  · rintro ⟨i, h_eq, h_uni⟩
    have h_i : i ≠ 0 := fun h_i => absurd h₀ (by rwa [h_i] at h_eq)
    use i.pred h_i,
      show p (Fin.succ (Fin.pred i _)) ≠ q (Fin.succ (Fin.pred i _)) by rwa [Fin.succ_pred]
    intro y hy
    simp [Eq.symm (h_uni _ hy)]
  · rintro ⟨i, h_eq, h_uni⟩
    use i.succ, h_eq
    intro y hy
    rw [← Fin.pred_inj (ha := (?ha : y ≠ 0)) (hb := (?hb : i.succ ≠ 0)),
      Fin.pred_succ]
    case ha =>
      contrapose hy
      rw [hy, h₀]
    case hb =>
      apply Fin.succ_ne_zero
    apply h_uni
    simp [π, hy]

theorem adjacent.symm {p q : Q n} : q ∈ p.adjacent ↔ p ∈ q.adjacent := by
  simp [adjacent, ne_comm]

end Q

/-! ## The vector space -/

/-- The free vector space on vertices of a hypercube, defined inductively. -/
abbrev V : ℕ → Type
  | 0 => ℝ
  | n + 1 => V n × V n

@[simp]
theorem V_zero : V 0 = ℝ := rfl

@[simp]
theorem V_succ {n : ℕ} : V (n + 1) = (V n × V n) := rfl

namespace V

theorem ext {n : ℕ} {p q : V n.succ} (h₁ : p.1 = q.1) (h₂ : p.2 = q.2) : p = q := Prod.ext h₁ h₂

variable (n : ℕ)

/-! `V n` is a real vector space whose equality relation is computable. -/

instance : DecidableEq (V n) := by
  induction n
  all_goals dsimp only [V]; infer_instance

instance : AddCommGroup (V n) := by
  induction n
  all_goals dsimp only [V]; infer_instance


instance : Module ℝ (V n) := by
  induction n with
  | zero => exact inferInstanceAs (Module ℝ ℝ)
  | succ n ih => exact inferInstanceAs (Module ℝ (V n × V n))

end V

/-- The basis of `V` indexed by the hypercube, defined inductively. -/
noncomputable def e : ∀ {n}, Q n → V n
  | 0 => fun _ => (1 : ℝ)
  | Nat.succ _ => fun x => cond (x 0) (e (π x), 0) (0, e (π x))

@[simp]
theorem e_zero_apply (x : Q 0) : e x = (1 : ℝ) :=
  rfl

/-- The dual basis to `e`, defined inductively. -/
noncomputable def ε : ∀ {n : ℕ}, Q n → V n →ₗ[ℝ] ℝ
  | 0, _ => LinearMap.id
  | Nat.succ _, p =>
    cond (p 0) ((ε <| π p).comp <| LinearMap.fst _ _ _) ((ε <| π p).comp <| LinearMap.snd _ _ _)

variable {n : ℕ}

theorem duality (p q : Q n) : ε p (e q) = if p = q then 1 else 0 := by
  induction n with
  | zero => simp [Subsingleton.elim (α := Q 0) p q, ε, e]
  | succ n IH =>
    dsimp [ε, e]
    cases hp : p 0 <;> cases hq : q 0
    all_goals
      simp only [Bool.cond_true, Bool.cond_false, LinearMap.fst_apply, LinearMap.snd_apply,
        LinearMap.comp_apply, IH]
      congr 1; simp [Q.succ_n_eq, hp, hq]

/-- Any vector in `V n` annihilated by all `ε p`'s is zero. -/
theorem epsilon_total {v : V n} (h : ∀ p : Q n, (ε p) v = 0) : v = 0 := by
  induction n with
  | zero => dsimp [ε] at h; exact h fun _ => true
  | succ n ih =>
    obtain ⟨v₁, v₂⟩ := v
    apply V.ext <;> change _ = (0 : V n) <;> simp only <;> apply ih <;> intro p <;>
      [let q : Q n.succ := fun i => if h : i = 0 then true else p (i.pred h);
      let q : Q n.succ := fun i => if h : i = 0 then false else p (i.pred h)]
    all_goals
      specialize h q
      first
      | rw [ε, show q 0 = true from rfl, Bool.cond_true] at h
      | rw [ε, show q 0 = false from rfl, Bool.cond_false] at h
      rwa [show p = π q by ext; simp [q, Fin.succ_ne_zero, π]]

open Module

/-- `e` and `ε` are dual families of vectors. It implies that `e` is indeed a basis
and `ε` computes coefficients of decompositions of vectors on that basis. -/
theorem dualBases_e_ε (n : ℕ) : DualBases (@e n) (@ε n) where
  eval_same := by simp [duality]
  eval_of_ne _ _ h := by simp [duality, h]
  total h := sub_eq_zero.mp <| epsilon_total fun i ↦ by
    simpa only [map_sub, sub_eq_zero] using h i

/-! We will now derive the dimension of `V`, first as a cardinal in `dim_V` and,
since this cardinal is finite, as a natural number in `finrank_V` -/

theorem dim_V : Module.rank ℝ (V n) = 2 ^ n := by
  have : Module.rank ℝ (V n) = (2 ^ n : ℕ) := by
    rw [rank_eq_card_basis (dualBases_e_ε _).basis, Q.card]
  assumption_mod_cast

instance : FiniteDimensional ℝ (V n) :=
  (dualBases_e_ε _).basis.finiteDimensional_of_finite

theorem finrank_V : finrank ℝ (V n) = 2 ^ n := by
  have := @dim_V n
  rw [← finrank_eq_rank] at this; assumption_mod_cast

/-! ## The linear map -/

/-- The linear operator $`f_n` corresponding to Huang's matrix $`A_n`,
defined inductively as a ℝ-linear map from `V n` to `V n`. -/
noncomputable def f : ∀ n, V n →ₗ[ℝ] V n
  | 0 => 0
  | n + 1 =>
    LinearMap.prod (LinearMap.coprod (f n) LinearMap.id) (LinearMap.coprod LinearMap.id (-f n))

/-! The preceding definition uses linear map constructions to automatically
get that `f` is linear, but its values are somewhat buried as a side-effect.
The next two lemmas unbury them. -/

@[simp]
theorem f_zero : f 0 = 0 :=
  rfl

theorem f_succ_apply (v : V n.succ) : f n.succ v = (f n v.1 + v.2, v.1 - f n v.2) := by
  cases v
  rw [f]
  simp only [sub_eq_add_neg]
  exact rfl

/-! In the next statement, the explicit conversion `(n : ℝ)` of `n` to a real number
is necessary since otherwise `n • v` refers to the multiplication defined
using only the addition of `V`. -/

theorem f_squared (v : V n) : (f n) (f n v) = (n : ℝ) • v := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_smul, f_zero, LinearMap.zero_apply]
  | succ n IH =>
    cases v; rw [f_succ_apply, f_succ_apply]; simp [IH, add_smul (n : ℝ) 1, add_assoc]; abel

/-! We now compute the matrix of `f` in the `e` basis (`p` is the line index,
`q` the column index). -/

open scoped Classical in
theorem f_matrix (p q : Q n) : |ε q (f n (e p))| = if p ∈ q.adjacent then 1 else 0 := by
  induction n with
  | zero =>
    dsimp [f]
    simp [Q.not_adjacent_zero]
  | succ n IH =>
    have ite_nonneg : ite (π q = π p) (1 : ℝ) 0 ≥ 0 := by split_ifs <;> norm_num
    dsimp only [e, ε, f, V]; rw [LinearMap.prod_apply]; dsimp; cases hp : p 0 <;> cases hq : q 0
    all_goals
      repeat rw [Bool.cond_true]
      repeat rw [Bool.cond_false]
      simp [hp, hq, IH, duality, abs_of_nonneg ite_nonneg, Q.adj_iff_proj_eq,
        Q.adj_iff_proj_adj]

/-- The linear operator $`g_m` corresponding to Knuth's matrix $`B_m`. -/
noncomputable def g (m : ℕ) : V m →ₗ[ℝ] V m.succ :=
  LinearMap.prod (f m + Real.sqrt (m + 1) • LinearMap.id) LinearMap.id

/-! In the following lemmas, `m` will denote a natural number. -/

variable {m : ℕ}

/-! Again we unpack what are the values of `g`. -/

theorem g_apply : ∀ v, g m v = (f m v + Real.sqrt (m + 1) • v, v) := by
  delta g; intro v; simp

theorem g_injective : Injective (g m) := by
  rw [g]
  intro x₁ x₂ h
  simp only [V, LinearMap.prod_apply, LinearMap.id_apply, Prod.mk_inj, Function.prod_apply] at h
  exact h.right

theorem f_image_g (w : V m.succ) (hv : ∃ v, g m v = w) : f m.succ w = Real.sqrt (m + 1) • w := by
  rcases hv with ⟨v, rfl⟩
  have : Real.sqrt (m + 1) * Real.sqrt (m + 1) = m + 1 := Real.mul_self_sqrt (mod_cast zero_le)
  rw [f_succ_apply, g_apply]
  simp [this, f_squared, smul_add, add_smul, smul_smul]
  abel

/-!
## The main proof

In this section, in order to enforce that `n` is positive, we write it as
`m + 1` for some natural number `m`. -/


/-! In the following, `⊓` and `⊔` will denote intersection and sums of ℝ-subspaces,
equipped with their subspace structures. The notations come from the general
theory of lattices, with inf and sup (also known as meet and join). -/

open scoped Classical in
/-- If a subset `H` of `Q (m+1)` has cardinal at least `2^m + 1` then the
subspace of `V (m+1)` spanned by the corresponding basis vectors non-trivially
intersects the range of `g m`. -/
theorem exists_eigenvalue (H : Set (Q m.succ)) (hH : #(Set.toFinset H) ≥ 2 ^ m + 1) :
    ∃ y ∈ Submodule.span ℝ (e '' H) ⊓ range (g m), y ≠ 0 := by
  let W := Submodule.span ℝ (e '' H)
  let img := range (g m)
  suffices 0 < Module.rank ℝ {x // x ∈ W ⊓ img} by
    exact mod_cast exists_mem_ne_zero_of_rank_pos this
  have dim_le : Module.rank ℝ {x // x ∈ W ⊔ img} ≤ 2 ^ (m + 1 : Cardinal) := by
    convert! ← Submodule.rank_le (W ⊔ img)
    rw [← Nat.cast_succ]
    apply dim_V
  have dim_add : Module.rank ℝ {x // x ∈ W ⊔ img} + Module.rank ℝ {x // x ∈ W ⊓ img} = Module.rank ℝ {x // x ∈ W} + 2 ^ m := by
    convert! ← Submodule.rank_sup_add_rank_inf_eq W img
    rw [rank_range_of_injective (g m) g_injective]
    apply dim_V
  have dimW : Module.rank ℝ {x // x ∈ W} = card H := by
    have li : LinearIndependent ℝ (H.domRestrict e) := by
      convert! (dualBases_e_ε m.succ).basis.linearIndependent.comp _ Subtype.val_injective
      rw [(dualBases_e_ε _).coe_basis]
      rfl
    have hdW := rank_span li
    rw [Set.range_domRestrict] at hdW
    convert! hdW
    rw [← (dualBases_e_ε _).coe_basis, Cardinal.mk_image_eq (dualBases_e_ε _).basis.injective,
      Cardinal.mk_fintype]
  rw [← finrank_eq_rank ℝ] at dim_le dim_add dimW ⊢
  rw [← finrank_eq_rank ℝ, ← finrank_eq_rank ℝ] at dim_add
  norm_cast at dim_le dim_add dimW ⊢
  rw [pow_succ'] at dim_le
  rw [Set.toFinset_card] at hH
  linarith

open scoped Classical in
/-- *Huang sensitivity theorem* also known as the *Huang degree theorem* -/
theorem huang_degree_theorem (H : Set (Q m.succ)) (hH : #(Set.toFinset H) ≥ 2 ^ m + 1) :
    ∃ q, q ∈ H ∧ Real.sqrt (m + 1) ≤ #(Set.toFinset (H ∩ q.adjacent)) := by
  rcases exists_eigenvalue H hH with ⟨y, ⟨⟨y_mem_H, y_mem_g⟩, y_ne⟩⟩
  have coeffs_support : ((dualBases_e_ε m.succ).coeffs y).support ⊆ H.toFinset := by
    intro p p_in
    rw [Finsupp.mem_support_iff] at p_in
    rw [Set.mem_toFinset]
    exact (dualBases_e_ε _).mem_of_mem_span y_mem_H p p_in
  obtain ⟨q, H_max⟩ : ∃ q : Q m.succ, ∀ q' : Q m.succ, |(ε q' :) y| ≤ |ε q y| :=
    Finite.exists_max _
  have H_q_pos : 0 < |ε q y| := by
    contrapose! y_ne
    exact epsilon_total fun p => abs_nonpos_iff.mp (le_trans (H_max p) y_ne)
  refine ⟨q, (dualBases_e_ε _).mem_of_mem_span y_mem_H q (abs_pos.mp H_q_pos), ?_⟩
  let s := Real.sqrt (m + 1)
  suffices s * |ε q y| ≤ _ * |ε q y| from (mul_le_mul_iff_left₀ H_q_pos).mp ‹_›
  let coeffs := (dualBases_e_ε m.succ).coeffs
  calc
    s * |ε q y| = |ε q (s • y)| := by
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    _ = |ε q (f m.succ y)| := by rw [← f_image_g y (by simpa using! y_mem_g)]
    _ = |ε q (f m.succ (lc _ (coeffs y)))| := by rw [(dualBases_e_ε _).lc_coeffs y]
    _ =
        |(coeffs y).sum fun (i : Q m.succ) (a : ℝ) =>
            a • (ε q ∘ f m.succ ∘ fun i : Q m.succ => e i) i| := by
      rw [lc_def, (f m.succ).map_finsupp_linearCombination, (ε q).map_finsupp_linearCombination,
           Finsupp.linearCombination_apply]
    _ ≤ ∑ p ∈ (coeffs y).support, |coeffs y p * (ε q <| f m.succ <| e p)| :=
      (norm_sum_le _ fun p => coeffs y p * _)
    _ = ∑ p ∈ (coeffs y).support, |coeffs y p| * ite (p ∈ q.adjacent) 1 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [abs_mul]
      exact congrArg (fun z : ℝ => |coeffs y p| * z) (f_matrix p q)
    _ = ∑ p ∈ (coeffs y).support with p ∈ q.adjacent, |coeffs y p| := by
      simp [sum_filter]
    _ ≤ ∑ p ∈ (coeffs y).support with p ∈ q.adjacent, |coeffs y q| := sum_le_sum fun p _ ↦ H_max p
    _ = #{p ∈ (coeffs y).support | p ∈ q.adjacent} * |coeffs y q| := by
      rw [sum_const, nsmul_eq_mul]
    _ = #((coeffs y).support ∩ q.adjacent.toFinset) * |coeffs y q| := by
      congr with x; simp
    _ ≤ #(H ∩ q.adjacent).toFinset * |ε q y| := by
      refine (mul_le_mul_iff_left₀ H_q_pos).2 ?_
      norm_cast
      apply card_le_card
      rw [Set.toFinset_inter]
      convert! inter_subset_inter_right coeffs_support

end

end Sensitivity
/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Boolean Function Definitions

Core definitions for Boolean functions on the hypercube `Fin n → Bool`,
including sensitivity.
-/

namespace Sensitivity

/-- A Boolean function on n variables. -/
abbrev BoolFun (n : ℕ) := (Fin n → Bool) → Bool

variable {n : ℕ}

/-- Flip the i-th bit of an input. -/
def flipBit (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

@[simp]
theorem flipBit_apply_same (x : Fin n → Bool) (i : Fin n) :
    flipBit x i i = !x i := by
  simp [flipBit]

@[simp]
theorem flipBit_apply_ne (x : Fin n → Bool) (i : Fin n) {j : Fin n} (h : j ≠ i) :
    flipBit x i j = x j := by
  simp [flipBit, Function.update_of_ne h]

@[simp]
theorem flipBit_flipBit_same (x : Fin n → Bool) (i : Fin n) :
    flipBit (flipBit x i) i = x := by
  ext j
  by_cases h : j = i
  · subst h; simp [flipBit, Bool.not_not]
  · simp [flipBit, Function.update_of_ne h]

theorem flipBit_ne_self (x : Fin n → Bool) (i : Fin n) :
    flipBit x i ≠ x := by
  intro h
  have := congr_fun h i
  simp [flipBit] at this

theorem flipBit_injective (x : Fin n → Bool) : Function.Injective (flipBit x) := by
  intro i j hij
  by_contra h
  push Not at h
  have h1 : flipBit x i i = !x i := flipBit_apply_same x i
  have h2 : flipBit x j i = x i := flipBit_apply_ne x j h
  rw [congr_fun hij i, h2] at h1
  simp at h1

/-- Whether f is sensitive at input x in coordinate i. -/
def BoolFun.sensitiveAt (f : BoolFun n) (x : Fin n → Bool) (i : Fin n) : Prop :=
  f (flipBit x i) ≠ f x

instance (f : BoolFun n) (x : Fin n → Bool) (i : Fin n) :
    Decidable (f.sensitiveAt x i) :=
  inferInstanceAs (Decidable (f (flipBit x i) ≠ f x))

/-- The local sensitivity of f at input x: number of sensitive coordinates. -/
def BoolFun.localSensitivity (f : BoolFun n) (x : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => f.sensitiveAt x i).card

/-- The sensitivity of f: maximum local sensitivity over all inputs. -/
noncomputable def BoolFun.sensitivity (f : BoolFun n) : ℕ :=
  Finset.univ.sup (fun x => f.localSensitivity x)

/-- The sensitivity is at most n. -/
theorem BoolFun.sensitivity_le (f : BoolFun n) : f.sensitivity ≤ n := by
  apply Finset.sup_le
  intro x _
  unfold localSensitivity
  calc (Finset.univ.filter fun i => f.sensitiveAt x i).card
      ≤ Finset.univ.card := Finset.card_filter_le _ _
    _ = n := Finset.card_fin n

/-- The local sensitivity is at most the sensitivity. -/
theorem BoolFun.localSensitivity_le_sensitivity (f : BoolFun n) (x : Fin n → Bool) :
    f.localSensitivity x ≤ f.sensitivity := by
  exact Finset.le_sup (f := fun x => f.localSensitivity x) (Finset.mem_univ x)

/-- Flip all bits in a set of coordinates. -/
def flipCoords (x : Fin n → Bool) (S : Finset (Fin n)) : Fin n → Bool :=
  fun j => if j ∈ S then !x j else x j

end Sensitivity

/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Multilinear Representation and Degree

Every Boolean function has a unique multilinear polynomial representation
over ℤ. We define the Möbius coefficients and the degree.

## Main definitions

- `BoolFun.moebius` — the Möbius coefficient c_S of f
- `BoolFun.degree` — the multilinear degree
-/

namespace Sensitivity

variable {n : ℕ}

/-- Indicator assignment: x_i = true iff i ∈ S. -/
def indicator (S : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ S)

@[simp]
theorem indicator_mem {S : Finset (Fin n)} {i : Fin n} :
    indicator S i = true ↔ i ∈ S := by
  simp [indicator]

@[simp]
theorem indicator_not_mem {S : Finset (Fin n)} {i : Fin n} :
    indicator S i = false ↔ i ∉ S := by
  simp [indicator]

/-- The integer encoding of a Bool: true ↦ 1, false ↦ 0. -/
def boolToInt (b : Bool) : ℤ := if b then 1 else 0

@[simp] theorem boolToInt_true : boolToInt true = 1 := rfl
@[simp] theorem boolToInt_false : boolToInt false = 0 := rfl

/-- The Möbius coefficient of f at S: coefficient of ∏_{i∈S} x_i
    in the unique multilinear polynomial representing f.
    Computed by inclusion-exclusion: c_S = ∑_{T⊆S} (-1)^{|S|-|T|} f(1_T). -/
def BoolFun.moebius (f : BoolFun n) (S : Finset (Fin n)) : ℤ :=
  ∑ T ∈ S.powerset,
    (-1) ^ (S.card - T.card) * boolToInt (f (indicator T))

/-- The multilinear degree of f: maximum |S| over S with nonzero Möbius coefficient. -/
noncomputable def BoolFun.degree (f : BoolFun n) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => f.moebius S ≠ 0)).sup
    Finset.card

/-- The degree is at most n. -/
theorem BoolFun.degree_le (f : BoolFun n) : f.degree ≤ n := by
  apply Finset.sup_le
  intro S hS
  rw [Finset.mem_filter] at hS
  exact le_trans (Finset.card_le_univ S) (le_of_eq (Fintype.card_fin n))

/-- If the degree is d > 0, there exists a set S of size d with nonzero coefficient. -/
theorem BoolFun.exists_degree_witness (f : BoolFun n) (hd : 0 < f.degree) :
    ∃ S : Finset (Fin n), S.card = f.degree ∧ f.moebius S ≠ 0 := by
  unfold degree at hd ⊢
  set F := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => f.moebius S ≠ 0)
  have hne : F.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [F, h] at hd
  obtain ⟨S, hS, heq⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  rw [Finset.mem_filter] at hS
  exact ⟨S, heq.symm, hS.2⟩

end Sensitivity

/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Subcube Restriction

We define "restriction" of a Boolean function by fixing some coordinates,
and prove that this preserves relevant properties.
-/

namespace Sensitivity

variable {n : ℕ}

/-- Embed an assignment into the "restricted" hypercube: keep values for
    coordinates in `free`, use `base` for the rest. -/
def embed (free : Finset (Fin n)) (base : Fin n → Bool)
    (x : Fin n → Bool) : Fin n → Bool :=
  fun j => if j ∈ free then x j else base j

/-- Restriction of f: fix coordinates outside `free` to `base`. -/
def BoolFun.restrictTo (f : BoolFun n) (free : Finset (Fin n))
    (base : Fin n → Bool) : BoolFun n :=
  fun x => f (embed free base x)

theorem embed_flipBit_free (free : Finset (Fin n)) (base x : Fin n → Bool)
    (i : Fin n) (hi : i ∈ free) :
    embed free base (flipBit x i) = flipBit (embed free base x) i := by
  funext j
  by_cases hji : j = i
  · subst hji; simp [embed, flipBit, hi]
  · by_cases hj : j ∈ free
    · simp [embed, hj, flipBit, Function.update_of_ne hji]
    · simp only [embed, hj, ↓reduceIte, flipBit]
      rw [Function.update_of_ne hji]
      simp [embed, hj]

theorem embed_flipBit_nonfree (free : Finset (Fin n)) (base x : Fin n → Bool)
    (i : Fin n) (hi : i ∉ free) :
    embed free base (flipBit x i) = embed free base x := by
  funext j
  simp only [embed, flipBit]
  by_cases hj : j ∈ free
  · simp [hj, Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
  · simp [hj]

/-- Flipping a coordinate outside `free` doesn't change the restriction. -/
theorem BoolFun.restrictTo_flipBit_nonfree (f : BoolFun n) (free : Finset (Fin n))
    (base : Fin n → Bool) (x : Fin n → Bool) (i : Fin n) (hi : i ∉ free) :
    f.restrictTo free base (flipBit x i) = f.restrictTo free base x := by
  unfold restrictTo
  rw [embed_flipBit_nonfree free base x i hi]

/-- The restriction is not sensitive outside `free`. -/
theorem BoolFun.restrictTo_not_sensitiveAt_nonfree (f : BoolFun n) (free : Finset (Fin n))
    (base : Fin n → Bool) (x : Fin n → Bool) (i : Fin n) (hi : i ∉ free) :
    ¬(f.restrictTo free base).sensitiveAt x i := by
  unfold sensitiveAt
  push Not
  exact f.restrictTo_flipBit_nonfree free base x i hi

/-- Sensitivity of the restriction is at most the sensitivity of f. -/
theorem BoolFun.restrictTo_sensitivity_le (f : BoolFun n) (free : Finset (Fin n))
    (base : Fin n → Bool) :
    (f.restrictTo free base).sensitivity ≤ f.sensitivity := by
  apply Finset.sup_le
  intro x _
  apply le_trans _ (f.localSensitivity_le_sensitivity (embed free base x))
  unfold localSensitivity
  apply Finset.card_le_card
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hi
  unfold sensitiveAt at hi ⊢
  by_cases him : i ∈ free
  · unfold restrictTo at hi
    rw [embed_flipBit_free free base x i him] at hi
    exact hi
  · exfalso
    exact f.restrictTo_not_sensitiveAt_nonfree free base x i him hi

/-- Embedding the indicator of T ⊆ S ⊆ free with base = false
    gives back the indicator of T. -/
theorem embed_indicator_subset (free S T : Finset (Fin n))
    (hS : S ⊆ free) (hT : T ⊆ S) :
    embed free (fun _ => false) (indicator T) = indicator T := by
  funext j
  simp only [embed]
  by_cases hj : j ∈ free
  · simp [hj]
  · simp [hj, indicator]
    intro hjT
    exact absurd (hS (hT hjT)) hj

/-- When we restrict with base = false, the Möbius coefficient at
    S ⊆ free is preserved. -/
theorem BoolFun.restrictTo_moebius_subset (f : BoolFun n) (free : Finset (Fin n))
    (S : Finset (Fin n)) (hS : S ⊆ free) :
    (f.restrictTo free (fun _ => false)).moebius S = f.moebius S := by
  unfold moebius restrictTo
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.mem_powerset] at hT
  congr 1
  rw [embed_indicator_subset free S T hS hT]

/-- Key lemma: if f has degree d ≥ 1, there exists S with |S| = d,
    f.moebius S ≠ 0, and the restriction preserves the coefficient. -/
theorem BoolFun.exists_fullDegree_restriction (f : BoolFun n) (hd : 0 < f.degree) :
    ∃ S : Finset (Fin n),
      S.card = f.degree ∧
      f.moebius S ≠ 0 ∧
      (f.restrictTo S (fun _ => false)).moebius S ≠ 0 := by
  obtain ⟨S, hcard, hne⟩ := f.exists_degree_witness hd
  exact ⟨S, hcard, hne, by rwa [f.restrictTo_moebius_subset S S Finset.Subset.rfl]⟩

end Sensitivity

/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Parity Function and Imbalance Lemma

The parity function and its interaction with Boolean functions and sensitivity.

## Main results

- `parity_flipBit` — flipping a bit negates the parity
- `moebius_parity_sum` — the Möbius coefficient relates to parity-weighted sum
- `fullDegree_imbalance` — if f has full degree n, one "parity-sign class"
  has more than half the vertices
-/

namespace Sensitivity

variable {n : ℕ}

/-- Parity: (-1)^(number of true bits). -/
def parity (x : Fin n → Bool) : ℤ :=
  (-1) ^ (Finset.univ.filter (fun i => x i)).card

/-- ±1 encoding of a Boolean function: true ↦ 1, false ↦ -1. -/
def BoolFun.pmOne (f : BoolFun n) (x : Fin n → Bool) : ℤ :=
  if f x then 1 else -1

/-- The parity-signed function: g(x) = f_pm(x) · parity(x). -/
def BoolFun.paritySigned (f : BoolFun n) (x : Fin n → Bool) : ℤ :=
  f.pmOne x * parity x

theorem BoolFun.pmOne_ne_zero (f : BoolFun n) (x : Fin n → Bool) :
    f.pmOne x ≠ 0 := by
  unfold pmOne; split <;> omega

theorem parity_ne_zero (x : Fin n → Bool) : parity x ≠ 0 := by
  unfold parity; positivity

private theorem filter_flipBit_true (x : Fin n → Bool) (i : Fin n) (hi : x i = true) :
    Finset.univ.filter (fun j : Fin n => flipBit x i j = true) =
    (Finset.univ.filter (fun j : Fin n => x j = true)).erase i := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · intro hj
    by_cases hji : j = i
    · subst hji; simp [flipBit_apply_same, hi] at hj
    · exact ⟨hji, by rwa [flipBit_apply_ne x i hji] at hj⟩
  · intro ⟨hji, hj⟩
    rwa [flipBit_apply_ne x i hji]

private theorem filter_flipBit_false (x : Fin n → Bool) (i : Fin n) (hi : x i = false) :
    Finset.univ.filter (fun j : Fin n => flipBit x i j = true) =
    insert i (Finset.univ.filter (fun j : Fin n => x j = true)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro hj
    by_cases hji : j = i
    · left; exact hji
    · right; rwa [flipBit_apply_ne x i hji] at hj
  · intro hj
    rcases hj with rfl | hj
    · simp [flipBit_apply_same, hi]
    · by_cases hji : j = i
      · subst hji; simp [flipBit_apply_same, hi]
      · rwa [flipBit_apply_ne x i hji]

/-- Flipping a bit negates the parity. -/
theorem parity_flipBit (x : Fin n → Bool) (i : Fin n) :
    parity (flipBit x i) = -parity x := by
  unfold parity
  have key : ∀ (a b : ℕ), a + 1 = b ∨ b + 1 = a →
      (-1 : ℤ) ^ a = -((-1 : ℤ) ^ b) := by
    intro a b hab
    rcases hab with ⟨rfl⟩ | ⟨rfl⟩ <;> simp [pow_succ]
  apply key
  cases hxi : x i
  · right
    have hS : Finset.univ.filter (fun j : Fin n => flipBit x i j) =
              insert i (Finset.univ.filter (fun j : Fin n => x j)) := by
      ext j; simp [flipBit]; by_cases h : j = i <;> simp [h, hxi, Function.update]
    have hni : i ∉ Finset.univ.filter (fun j : Fin n => x j) := by simp [hxi]
    rw [hS, Finset.card_insert_of_notMem hni]
  · left
    have hS : Finset.univ.filter (fun j : Fin n => flipBit x i j) =
              (Finset.univ.filter (fun j : Fin n => x j)).erase i := by
      ext j; simp [flipBit]; by_cases h : j = i <;> simp [h, hxi, Function.update]
    have hi : i ∈ Finset.univ.filter (fun j : Fin n => x j) := by simp [hxi]
    rw [hS, Finset.card_erase_of_mem hi]
    have hpos := Finset.card_pos.mpr ⟨i, hi⟩
    omega

/-- If paritySigned is the same at x and flipBit x i, then f is sensitive there.

    Proof: parity flips sign under flipBit. If f_pm · parity stays the same,
    f_pm must also flip, so f changes value. -/
theorem BoolFun.sensitiveAt_of_paritySigned_eq (f : BoolFun n)
    (x : Fin n → Bool) (i : Fin n)
    (h : f.paritySigned (flipBit x i) = f.paritySigned x) :
    f.sensitiveAt x i := by
  unfold sensitiveAt
  unfold paritySigned pmOne at h
  rw [parity_flipBit] at h
  -- h : (if f (flipBit x i) then 1 else -1) * -parity x =
  --     (if f x then 1 else -1) * parity x
  intro heq
  rw [heq] at h
  have hpnz := parity_ne_zero x
  -- Now h says: (if f x then 1 else -1) * -parity x = (if f x then 1 else -1) * parity x
  -- So (if f x then 1 else -1) * (-parity x - parity x) = 0
  have : (if f x then (1 : ℤ) else -1) * (-parity x - parity x) = 0 := by linarith
  rw [show -parity x - parity x = -2 * parity x from by ring] at this
  have := mul_eq_zero.mp this
  rcases this with h1 | h1
  · split_ifs at h1; all_goals omega
  · exact hpnz (by linarith)

/-- The parity sum over all Boolean vectors is zero for n ≥ 1.
    Proof: pairing x with flipBit x 0 gives an involution that negates parity. -/
private theorem parity_sum_zero (hn : 0 < n) :
    ∑ x : Fin n → Bool, parity x = 0 := by
  have i₀ : Fin n := ⟨0, hn⟩
  -- flipBit · i₀ is a bijection (it's an involution)
  have hbij : Function.Bijective (fun x : Fin n → Bool => flipBit x i₀) :=
    ⟨fun a b h => by
       -- h : flipBit a i₀ = flipBit b i₀ (after beta-reduction)
       have h' : flipBit a i₀ = flipBit b i₀ := h
       calc a = flipBit (flipBit a i₀) i₀ := (flipBit_flipBit_same a i₀).symm
         _ = flipBit (flipBit b i₀) i₀ := by rw [h']
         _ = b := flipBit_flipBit_same b i₀,
     fun y => ⟨flipBit y i₀, flipBit_flipBit_same y i₀⟩⟩
  have h : ∑ x : Fin n → Bool, parity x =
           ∑ x : Fin n → Bool, -parity x := by
    conv_lhs =>
      rw [← Fintype.sum_bijective _ hbij _ _ (fun x => rfl)]
    simp [parity_flipBit]
  linarith [Finset.sum_neg_distrib (f := fun x : Fin n → Bool => parity x)
              (s := Finset.univ)]

/-- The indicator function is a left inverse to the "true bits" map. -/
private theorem indicator_filter_true (x : Fin n → Bool) :
    indicator (Finset.univ.filter (fun i => x i)) = x := by
  ext i
  simp [indicator]

/-- The "true bits" map is a left inverse to indicator. -/
private theorem filter_true_indicator (T : Finset (Fin n)) :
    Finset.univ.filter (fun i => indicator T i) = T := by
  ext i
  simp [indicator]

/-- Key identity: the parity-weighted sum relates to the top Möbius coefficient.
    ∑_x f_pm(x) · parity(x) = 2 · (-1)^n · c_{univ}(f).

    This follows from expanding the Möbius coefficients and using the
    bijection between Boolean vectors and subsets. -/
theorem moebius_parity_sum (f : BoolFun n) (hn : 0 < n) :
    ∑ x : Fin n → Bool, f.paritySigned x =
    2 * (-1 : ℤ) ^ n * f.moebius Finset.univ := by
  -- Step 1: Express paritySigned in terms of boolToInt
  -- f.pmOne x = 2 * boolToInt(f x) - 1
  have pmOne_eq : ∀ x, f.pmOne x = 2 * boolToInt (f x) - 1 := by
    intro x; unfold BoolFun.pmOne boolToInt; split <;> ring
  simp_rw [BoolFun.paritySigned, pmOne_eq, sub_mul, Finset.sum_sub_distrib, one_mul]
  -- LHS = ∑ 2 * boolToInt(f x) * parity x - ∑ parity x
  rw [parity_sum_zero hn, sub_zero]
  -- Goal: ∑ x, 2 * boolToInt (f x) * parity x = 2 * (-1) ^ n * f.moebius univ
  -- Factor out 2 and reduce to the core identity
  suffices h : ∑ x : Fin n → Bool, boolToInt (f x) * parity x =
               (-1 : ℤ) ^ n * f.moebius Finset.univ by
    simp_rw [show ∀ x : Fin n → Bool,
      2 * boolToInt (f x) * parity x = 2 * (boolToInt (f x) * parity x) from
      fun x => by ring]
    rw [← Finset.mul_sum, h]; ring
  -- Now prove: ∑ x, boolToInt(f x) * parity x = (-1)^n * f.moebius univ
  unfold BoolFun.moebius parity
  -- RHS = (-1)^n * ∑ T ∈ univ.powerset, (-1)^(univ.card-T.card) * boolToInt(f(indicator T))
  rw [Finset.mul_sum]
  -- Simplify (-1)^n * (-1)^(univ.card-T.card) = (-1)^T.card
  conv_rhs =>
    arg 2; ext T
    rw [← mul_assoc, ← pow_add, Finset.card_univ, Fintype.card_fin]
    rw [show n + (n - Finset.card T) =
        Finset.card T + 2 * (n - Finset.card T) from by
      have : T.card ≤ n := by
        have := Finset.card_le_univ T
        rwa [Fintype.card_fin] at this
      omega]
    rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  -- Now both sides sum (-1)^card * boolToInt(f ...)
  -- LHS sums over x : Fin n → Bool with card = (filter true x).card
  -- RHS sums over T ∈ univ.powerset with card = T.card
  -- Use the bijection x ↔ (filter true x) / indicator T
  rw [show Finset.univ.powerset = (Finset.univ : Finset (Finset (Fin n))) from by
    ext S; simp]
  -- Now RHS = ∑ T : Finset (Fin n), (-1)^T.card * boolToInt(f(indicator T))
  -- Change the LHS sum using the bijection
  symm
  apply Fintype.sum_equiv
    (Equiv.ofBijective (fun T : Finset (Fin n) => indicator T)
      ⟨fun S T h => by
         have h' : indicator S = indicator T := h
         rw [← filter_true_indicator S, h', filter_true_indicator],
       fun x => ⟨Finset.univ.filter (fun i => x i), indicator_filter_true x⟩⟩)
  intro T
  change (-1 : ℤ) ^ T.card * boolToInt (f (indicator T)) = boolToInt (f (indicator T)) * (-1 : ℤ) ^ (Finset.univ.filter (fun i => indicator T i)).card
  rw [filter_true_indicator]
  ring

/-- If f has full degree (moebius at univ ≠ 0), the parity-weighted sum is nonzero. -/
theorem fullDegree_paritySigned_sum_ne_zero (f : BoolFun n) (hn : 0 < n)
    (h : f.moebius Finset.univ ≠ 0) :
    ∑ x : Fin n → Bool, f.paritySigned x ≠ 0 := by
  rw [moebius_parity_sum _ hn]
  apply mul_ne_zero
  apply mul_ne_zero
  · omega
  · positivity
  · exact h

/-- Imbalance: if the parity-weighted sum is nonzero, then one of the two
    "parity-sign classes" has more than 2^{n-1} elements. -/
theorem fullDegree_imbalance (f : BoolFun n) (hn : 0 < n)
    (h : f.moebius Finset.univ ≠ 0) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
      2 ^ (n - 1) < (Finset.univ.filter (fun x : Fin n → Bool =>
        f.paritySigned x = c)).card := by
  -- The parity-weighted sum is nonzero
  have hne := fullDegree_paritySigned_sum_ne_zero f hn h
  -- Each paritySigned value is ±1 (since pmOne is ±1 and parity is ±1)
  have hval : ∀ x : Fin n → Bool, f.paritySigned x = 1 ∨ f.paritySigned x = -1 := by
    intro x; unfold BoolFun.paritySigned BoolFun.pmOne parity
    rcases neg_one_pow_eq_or (R := ℤ)
      (Finset.univ.filter (fun i => x i)).card with h | h <;>
      cases f x <;> simp [h]
  -- Let A = {x | paritySigned x = 1}, B = {x | paritySigned x = -1}
  set A := Finset.univ.filter (fun x : Fin n → Bool => f.paritySigned x = 1)
  set B := Finset.univ.filter (fun x : Fin n → Bool => f.paritySigned x = -1)
  -- A ∪ B = univ and they are disjoint
  have hunion : A ∪ B = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
    exact iff_of_true (hval x) trivial
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hxA hxB
    linarith
  -- ∑ paritySigned = |A| - |B|
  have hsum : ∑ x : Fin n → Bool, f.paritySigned x = ↑A.card - ↑B.card := by
    have hA_sum : ∑ x ∈ A, f.paritySigned x = (A.card : ℤ) := by
      calc ∑ x ∈ A, f.paritySigned x = ∑ _ ∈ A, (1 : ℤ) :=
            Finset.sum_congr rfl (fun x hx => by
              simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx)
        _ = ↑A.card := by simp
    have hB_sum : ∑ x ∈ B, f.paritySigned x = -(↑B.card : ℤ) := by
      calc ∑ x ∈ B, f.paritySigned x = ∑ _ ∈ B, (-1 : ℤ) :=
            Finset.sum_congr rfl (fun x hx => by
              simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hx; exact hx)
        _ = -(↑B.card : ℤ) := by simp
    -- Decompose the sum over univ into A ∪ B
    have key : ∑ x ∈ A ∪ B, f.paritySigned x = ↑A.card - ↑B.card := by
      rw [Finset.sum_union hdisj, hA_sum, hB_sum]; ring
    rwa [hunion] at key
  -- |A| + |B| = 2^n (total number of Boolean vectors)
  have htotal : A.card + B.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
        Fintype.card_pi_const, Fintype.card_bool]
  -- Since sum ≠ 0, one of |A|, |B| must be > 2^(n-1)
  by_cases hA : A.card > 2 ^ (n - 1)
  · exact ⟨1, Or.inl rfl, hA⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    push Not at hA
    -- Unify the goal's filter expression with B
    show 2 ^ (n - 1) < B.card
    -- hA : A.card ≤ 2^(n-1), htotal : A.card + B.card = 2^n
    -- Need: 2^(n-1) < B.card
    -- Strict inequality: if B.card = 2^(n-1), then A.card = 2^(n-1), sum = 0, contradiction
    suffices hne' : B.card ≠ 2 ^ (n - 1) by
      -- Prove h2pow with concrete expressions, then abstract for omega
      have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 from by omega]
        rw [pow_succ]; ring
      set p := 2 ^ (n - 1)
      omega
    intro heq
    have hA_eq : A.card = 2 ^ (n - 1) := by
      have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [show n = (n - 1) + 1 from by omega]
        rw [pow_succ]; ring
      set p := 2 ^ (n - 1)
      omega
    apply hne
    rw [hsum, hA_eq, heq]; push_cast; omega

end Sensitivity

/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Bridge to Mathlib's Huang Theorem

Repackages Mathlib's `Sensitivity.huang_degree_theorem` in terms compatible
with our definitions.

The Mathlib formalization in `Archive.Sensitivity` originates from the
[lean-sensitivity](https://github.com/leanprover-community/lean-sensitivity)
project, a rapid community formalization of Huang's proof carried out shortly
after the paper appeared in 2019. That effort was a key inspiration for this
project.
-/

namespace Sensitivity

/-- Mathlib's Huang theorem restated with Finsets. -/
theorem huang_finset {m : ℕ} (H : Finset (Fin (m + 1) → Bool))
    (hH : 2 ^ m + 1 ≤ H.card) :
    ∃ q ∈ H, Real.sqrt (↑m + 1) ≤
      ↑(H.filter (fun p => ∃ i, p = flipBit q i)).card := by
  classical
  -- `Archive.Sensitivity` states Huang's theorem over `Set (Q m.succ)`.
  -- We bridge from our `Finset (Fin (m+1) → Bool)` without changing reducibility attributes.
  let HQ : Set (Q m.succ) := {x | (show Fin (m + 1) → Bool from x) ∈ H}
  let : DecidablePred (fun a : Q m.succ => a ∈ HQ) := Classical.decPred _
  let eEmb : Q m.succ ↪ (Fin (m + 1) → Bool) :=
    ⟨fun x => (show Fin (m + 1) → Bool from x), fun _ _ h => h⟩
  have hmap : HQ.toFinset.map eEmb = H := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [Set.mem_toFinset] at ha
      exact ha
    · intro hx
      refine ⟨x, ?_, rfl⟩
      rw [Set.mem_toFinset]
      exact hx
  have hHQcard : HQ.toFinset.card = H.card := by
    calc
      HQ.toFinset.card = (HQ.toFinset.map eEmb).card := by simp
      _ = H.card := by rw [hmap]
  have hHQ : HQ.toFinset.card ≥ 2 ^ m + 1 := by
    omega
  obtain ⟨q, hqH, hbound⟩ := huang_degree_theorem HQ hHQ
  have hqH' : (show Fin (m + 1) → Bool from q) ∈ H := by
    simpa [HQ] using hqH
  refine ⟨(show Fin (m + 1) → Bool from q), hqH', le_trans hbound ?_⟩
  -- Show Card(↑H ∩ q.adjacent) ≤ ↑(H.filter ...).card
  push_cast [Nat.cast_le]
  apply Finset.card_le_card
  intro p hp
  simp only [Set.mem_toFinset, Set.mem_inter_iff] at hp
  rw [Finset.mem_filter]
  refine ⟨hp.1, ?_⟩
  -- hp.2 : p ∈ Q.adjacent q, i.e., ∃! i, q i ≠ p i
  -- Need: ∃ i, p = flipBit q i
  simp only [Q.adjacent, Set.mem_ofPred_eq] at hp
  obtain ⟨i, hne, huniq⟩ := hp.2
  exact ⟨i, funext fun j => by
    by_cases hji : j = i
    · subst hji; simp only [flipBit_apply_same]
      revert hne; cases q j <;> cases p j <;> simp
    · rw [flipBit_apply_ne _ _ hji]
      have := mt (huniq j) hji; push Not at this; exact this.symm⟩

end Sensitivity

/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The Sensitivity Theorem

**Main result**: For any Boolean function f of degree d ≥ 1,
the sensitivity satisfies s(f) ≥ √d.

This was conjectured by Nisan and Szegedy (1992) and proved by Hao Huang (2019).

## Proof outline

1. Find a d-dimensional subcube where f restricted has full degree d
   (the top Möbius coefficient c_S is nonzero, with |S| = d).
2. On this subcube, parity imbalance: the set
   `H = {x : paritySigned(x) = c}` for some c ∈ {-1, 1} has |H| > 2^{d-1}.
3. Apply Huang's theorem: some q ∈ H has ≥ √d neighbors in H.
4. Each neighbor y of q in H satisfies paritySigned(y) = paritySigned(q),
   and since y = flipBit q i, this implies f is sensitive at q in direction i.
   Each neighbor contributes a distinct sensitive coordinate.
5. Sensitivity on the subcube ≤ sensitivity of f, concluding s(f) ≥ √d.
-/

namespace Sensitivity

/-- **Sensitivity Theorem** (Huang 2019).
    For any Boolean function f of degree d ≥ 1,
    the sensitivity satisfies s(f) ≥ ⌈√d⌉, i.e., √d ≤ s(f) as reals. -/
theorem sensitivity_ge_sqrt_degree {n : ℕ} (f : BoolFun n) (hd : 1 ≤ f.degree) :
    Real.sqrt (f.degree : ℝ) ≤ (f.sensitivity : ℝ) := by
  -- Step 1: Find d coordinates where the top Möbius coefficient is nonzero.
  -- exists_fullDegree_restriction gives us S with |S| = degree(f),
  -- and the restriction of f to S (fixing other coords to false)
  -- has moebius(S) ≠ 0.
  obtain ⟨S, hcard, _, hmoeb⟩ := f.exists_fullDegree_restriction (by omega)
  -- Now we have:
  --   S : Finset (Fin n)           — the "good" coordinates
  --   hcard : S.card = f.degree    — exactly d of them
  --   hmoeb : (f.restrictTo S (fun _ => false)).moebius S ≠ 0
  -- We abbreviate the restricted function for readability.
  set f' := f.restrictTo S (fun _ => false) with f'_def

  -- Step 2: Reindex to d dimensions.
  -- Since d ≥ 1, write d = m + 1 (needed for huang_finset which wants Fin (m+1)).
  obtain ⟨m, hm⟩ : ∃ m, f.degree = m + 1 := ⟨f.degree - 1, by omega⟩
  -- Build the equivalence e : S ≃ Fin (m+1), since |S| = d = m+1.
  have hcard' : Fintype.card S = Fintype.card (Fin (m + 1)) := by
    rw [Fintype.card_coe, Fintype.card_fin]; omega
  let e : S ≃ Fin (m + 1) := Fintype.equivOfCardEq hcard'
  -- toN maps each "new" coordinate i : Fin (m+1) back to its position in Fin n.
  let toN : Fin (m + 1) → Fin n := fun i => (e.symm i).val
  -- Define g : BoolFun (m+1), the reindexed function.
  -- Given y : Fin (m+1) → Bool, we build the n-dim input:
  --   coordinate j gets y(e ⟨j, _⟩) if j ∈ S, else false.
  let g : BoolFun (m + 1) := fun y =>
    f (fun j => if hj : j ∈ S then y (e ⟨j, hj⟩) else false)

  -- Step 3: Show g has full degree (moebius at univ ≠ 0).
  -- Strategy: g.moebius(univ) = f'.moebius(S), which is nonzero by hmoeb.
  -- The equality holds because the two sums are related by a bijection
  -- U ↦ U.map ⟨toN, toN_inj⟩ between subsets of Fin(m+1) and subsets of S.
  have toN_inj : Function.Injective toN :=
    fun i j h => e.symm.injective (Subtype.ext h)
  have hg_moeb : g.moebius Finset.univ ≠ 0 := by
    suffices h : g.moebius Finset.univ = f'.moebius S by rwa [h]
    -- Helper: toN (e ⟨j, hj⟩) = j
    have toN_e : ∀ (j : Fin n) (hj : j ∈ S), toN (e ⟨j, hj⟩) = j :=
      fun j hj => show (e.symm (e ⟨j, hj⟩)).val = j by simp
    unfold BoolFun.moebius
    apply Finset.sum_nbij (fun U => U.map ⟨toN, toN_inj⟩)
    · -- Maps into S.powerset
      intro U _; rw [Finset.mem_powerset]; intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj; exact (e.symm i).property
    · -- Injective
      exact fun _ _ _ _ h => Finset.map_injective ⟨toN, toN_inj⟩ h
    · -- Surjective
      intro T hT
      simp only [Finset.mem_coe, Finset.mem_powerset] at hT
      rw [Set.mem_image]
      refine ⟨T.preimage toN (toN_inj.injOn.mono (Set.subset_univ _)),
              Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.subset_univ _)),
              Finset.ext fun j => ?_⟩
      simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨i, hi, hij⟩ => hij ▸ hi,
             fun hj => ⟨e ⟨j, hT hj⟩,
               show toN (e ⟨j, hT hj⟩) ∈ T by rw [toN_e]; exact hj,
               toN_e j (hT hj)⟩⟩
    · -- Terms match: (-1)^(|univ|-|U|) * boolToInt(g(ind U))
      --            = (-1)^(|S|-|U.map|) * boolToInt(f'(ind(U.map)))
      intro U _
      congr 1
      · -- Exponents match
        congr 1
        rw [Finset.card_univ, Fintype.card_fin, Finset.card_map]; omega
      · -- boolToInt values match: g(indicator U) = f'(indicator(U.map ...))
        congr 1
        -- Both reduce to f applied to some input; show inputs equal
        change f (fun j => if hj : j ∈ S then indicator U (e ⟨j, hj⟩) else false) =
               f (embed S (fun _ => false) (indicator (U.map ⟨toN, toN_inj⟩)))
        congr 1; funext j; simp only [embed]
        by_cases hj : j ∈ S
        · simp only [hj, dite_true, ite_true, indicator,
                    Finset.mem_map, Function.Embedding.coeFn_mk]
          -- Goal: decide (e ⟨j, hj⟩ ∈ U) = decide (∃ a ∈ U, toN a = j)
          have hiff : (e ⟨j, hj⟩ ∈ U) ↔ (∃ a ∈ U, toN a = j) :=
            ⟨fun h => ⟨e ⟨j, hj⟩, h, toN_e j hj⟩,
             fun ⟨i, hi, hij⟩ => by
               rwa [show i = e ⟨j, hj⟩ from by
                 rw [← Equiv.apply_symm_apply e i]; congr 1
                 exact Subtype.ext hij] at hi⟩
          simp only [hiff]
        · simp only [hj, dite_false, ite_false]
  -- Step 4: Apply imbalance and Huang's theorem.
  obtain ⟨c, _, hH⟩ := fullDegree_imbalance g (Nat.succ_pos m) hg_moeb
  set H := Finset.univ.filter (fun x : Fin (m + 1) → Bool => g.paritySigned x = c)
  -- Simplify the exponent: (m+1)-1 = m, so 2^((m+1)-1) < H.card becomes 2^m < H.card.
  rw [show m + 1 - 1 = m from by omega] at hH
  obtain ⟨q, hqH, hq_bound⟩ := huang_finset H (by omega)
  have hq_par : g.paritySigned q = c := (Finset.mem_filter.mp hqH).2

  -- Step 5: Rewrite √(f.degree) as √(m+1) and reduce to a ℕ inequality.
  rw [show (f.degree : ℝ) = ↑m + 1 from by exact_mod_cast hm]
  apply le_trans hq_bound
  push_cast [Nat.cast_le]
  -- Goal: (H.filter (fun p => ∃ i, p = flipBit q i)).card ≤ f.sensitivity

  -- The n-dimensional embedding of q
  let embedQ : Fin n → Bool := fun j => if hj : j ∈ S then q (e ⟨j, hj⟩) else false

  -- Key helpers for the equivalence between dimensions
  have toN_e : ∀ (j : Fin n) (hj : j ∈ S), toN (e ⟨j, hj⟩) = j :=
    fun j hj => show (e.symm (e ⟨j, hj⟩)).val = j by simp
  have e_toN : ∀ (i : Fin (m + 1)), e ⟨toN i, (e.symm i).property⟩ = i :=
    fun i => show e (e.symm i) = i by simp
  have toN_mem : ∀ (i : Fin (m + 1)), toN i ∈ S := fun i => (e.symm i).property

  -- Flipping bit i in the (m+1)-dim world = flipping bit toN(i) in the n-dim world.
  have g_flip_eq : ∀ i, g (flipBit q i) = f (flipBit embedQ (toN i)) := by
    intro i; show f _ = f _; congr 1; funext j
    by_cases hj : j ∈ S
    · simp only [hj, dite_true]
      by_cases hji : j = toN i
      · -- j = toN i: both sides = !(q i)
        subst hji
        rw [show (e ⟨toN i, hj⟩ : Fin (m + 1)) = i from e_toN i,
            flipBit_apply_same, flipBit_apply_same]
        -- Goal is (!q i) = !embedQ (toN i) as Bool.not.
        -- We avoid `show` here because `!` is ambiguous between Bool.not and Not.
        -- Instead, prove embedQ (toN i) = q i and rewrite.
        have : embedQ (toN i) = q i := by
          change (if h : toN i ∈ S then q (e ⟨toN i, h⟩) else false) = q i
          rw [dif_pos (toN_mem i)]
          congr 1; exact e_toN i
        rw [this]
      · -- j ≠ toN i: both sides = q(e ⟨j, hj⟩)
        have : e ⟨j, hj⟩ ≠ i := fun h => hji (by rw [← toN_e j hj, h])
        rw [flipBit_apply_ne _ _ this, flipBit_apply_ne _ _ hji]
        show q (e ⟨j, hj⟩) = (if h : j ∈ S then q (e ⟨j, h⟩) else false)
        rw [dif_pos hj]
    · -- j ∉ S: both sides = false
      simp only [hj, dite_false]
      have : j ≠ toN i := fun h => hj (h ▸ toN_mem i)
      rw [flipBit_apply_ne _ _ this]
      show false = embedQ j
      show false = (if h : j ∈ S then q (e ⟨j, h⟩) else false)
      rw [dif_neg hj]

  -- If g is sensitive at q in direction i, then f is sensitive at embedQ in direction toN(i).
  have g_to_f : ∀ i, g.sensitiveAt q i → f.sensitiveAt embedQ (toN i) := by
    intro i hi; unfold BoolFun.sensitiveAt at hi ⊢; rwa [← g_flip_eq]

  -- Step 6: Chain the cardinality inequalities.
  calc (H.filter (fun p => ∃ i, p = flipBit q i)).card
      ≤ g.localSensitivity q := by
        -- Each neighbor p = flipBit q i in H has same paritySigned as q,
        -- so g is sensitive at q in direction i.
        unfold BoolFun.localSensitivity
        -- Strategy: the filtered neighbors ⊆ image of sensitive directions under flipBit q,
        -- and |image| ≤ |preimage| by card_image_le.
        have key : H.filter (fun p => ∃ i, p = flipBit q i) ⊆
            (Finset.univ.filter (fun i => g.sensitiveAt q i)).image (flipBit q) := by
          intro p hp
          simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hp ⊢
          obtain ⟨hp_par, i, rfl⟩ := hp
          exact ⟨i, g.sensitiveAt_of_paritySigned_eq q i (hp_par.trans hq_par.symm), rfl⟩
        exact le_trans (Finset.card_le_card key) Finset.card_image_le
    _ ≤ f.localSensitivity embedQ := by
        -- Injection via toN: sensitive dirs of g map to sensitive dirs of f.
        unfold BoolFun.localSensitivity
        apply Finset.card_le_card_of_injOn toN
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            g_to_f i (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => toN_inj h)
    _ ≤ f.sensitivity := f.localSensitivity_le_sensitivity embedQ

end Sensitivity

/-
Copyright (c) 2025. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Consequences of the Sensitivity Theorem

## Main results

- `degree_le_sensitivity_sq` — the degree is at most the square of sensitivity
-/

namespace Sensitivity

/-- The degree is at most the square of the sensitivity.
    Immediate corollary of the sensitivity theorem s(f) ≥ √deg(f):
    √d ≤ s implies d ≤ s². -/
theorem degree_le_sensitivity_sq {n : ℕ} (f : BoolFun n) :
    f.degree ≤ f.sensitivity ^ 2 := by
  by_cases hd : f.degree = 0
  · simp [hd]
  · have hd' : 1 ≤ f.degree := by omega
    have hsqrt := sensitivity_ge_sqrt_degree f hd'
    -- From √d ≤ s (as reals), squaring both sides: d ≤ s²
    -- Since d and s are naturals, this gives the result.
    -- From √d ≤ s we get d ≤ s²
    have hsq : (f.degree : ℝ) ≤ (f.sensitivity : ℝ) ^ 2 := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) f.degree),
                 Real.sqrt_nonneg (↑f.degree : ℝ)]
    exact_mod_cast hsq

end Sensitivity


namespace CubeInterpolation
open Finset MvPolynomial Sensitivity OMA.S_mo_204541_c2
variable {n : ℕ}

private theorem invert (s : Finset (Fin n)) (g : Finset (Fin n) → ℤ) :
    (∑ t ∈ s.powerset, ∑ u ∈ t.powerset, (-1 : ℤ) ^ (t.card - u.card) * g u) = g s := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi, ih]
    have h := ih (fun u => g (insert i u) - g u)
    suffices (∑ t ∈ s.powerset, ∑ u ∈ (insert i t).powerset,
        (-1 : ℤ) ^ ((insert i t).card - u.card) * g u) = g (insert i s) - g s by
      omega
    rw [← h]
    apply sum_congr rfl
    intro t ht
    have hit := notMem_mono (mem_powerset.mp ht) hi
    rw [sum_powerset_insert hit, ← sum_add_distrib]
    apply sum_congr rfl
    intro u hu
    have hiu := notMem_mono (mem_powerset.mp hu) hit
    have hle := card_le_card (mem_powerset.mp hu)
    rw [card_insert_of_notMem hit, card_insert_of_notMem hiu,
      show t.card + 1 - u.card = t.card - u.card + 1 by omega,
      Nat.add_sub_add_right, pow_succ]
    ring

noncomputable def bitPoly (m : ℝ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  C (2 * m)⁻¹ * (X i + C m)

noncomputable def poly (m : ℝ) (f : BoolFun n) : MvPolynomial (Fin n) ℝ :=
  ∑ s : Finset (Fin n), C (f.moebius s : ℝ) * ∏ i ∈ s, bitPoly m i

theorem bound (m : ℝ) (f : BoolFun n) : (poly m f).totalDegree ≤ f.degree := by
  apply totalDegree_finsetSum_le
  intro s hs
  by_cases h : f.moebius s = 0
  · simp [h]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ s, (1 : ℕ) := by
      apply sum_le_sum
      intro i _
      unfold bitPoly
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_add _ _).trans (by simp)
    _ = s.card := by simp
    _ ≤ f.degree := Finset.le_sup (f := Finset.card) (mem_filter.mpr ⟨hs, h⟩)

theorem value (m : ℝ) (hm : m ≠ 0) (f : BoolFun n) (x : Fin n → Bool) :
    eval (vertex m x) (poly m f) = (boolToInt (f x) : ℝ) := by
  let t := univ.filter (fun i => x i)
  have hb (i : Fin n) :
      eval (vertex m x) (bitPoly m i) = if i ∈ t then 1 else 0 := by
    simp [bitPoly, vertex, t]
    cases x i <;> simp [← two_mul]
    field_simp
  have ht : (univ.filter fun s : Finset (Fin n) => ∀ i ∈ s, i ∈ t) = t.powerset := by
    ext s
    simp [Finset.subset_iff]
  unfold poly
  simp only [map_sum, map_mul, eval_C, map_prod, hb, prod_boole, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, ht, ← Int.cast_sum]
  have hi : (∑ s ∈ t.powerset, f.moebius s) = boolToInt (f (indicator t)) :=
    invert t (fun u => boolToInt (f (indicator u)))
  rw [hi, show indicator t = x from Sensitivity.indicator_filter_true x]

end CubeInterpolation

open CubeInterpolation Sensitivity OMA.S_mo_204541_c2 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_204541_c2.main := by
  refine ⟨2, by norm_num, ?_⟩
  intro n m a b f F G hm _ _ hmin
  have hfit : fits m a b f (C a + poly m f) (C (b - 1) + poly m f) := by
    intro x
    simp only [map_add, eval_C, value m hm f x]
    cases f x <;> norm_num
  have hd (z : ℝ) : (C z + poly m f).totalDegree ≤ BoolFun.degree f := by
    refine (totalDegree_add _ _).trans (max_le ?_ (bound m f))
    simp
  obtain ⟨hF,hG⟩ := hmin _ _ hfit
  have h : max F.totalDegree G.totalDegree ≤ (sensitivity f)^2 :=
    (max_le (hF.trans (hd a)) (hG.trans (hd (b-1)))).trans (degree_le_sensitivity_sq f)
  rw [Real.rpow_two]
  exact_mod_cast h
