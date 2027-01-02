import OMAStatements.S_arxiv_2512_00819_c2
import Mathlib

/-!
Proof of arxiv-2512.00819-c2. The conjecture is from C. Ruan, https://arxiv.org/abs/2512.00819 (Appendix D).
Source of the argument: worked out for this edition, built on standard facts (the action of the quantum affine algebra on the q-shuffle
algebra, in the style of Lusztig, Green and Rosso).

Idea. The quantum affine algebra acts on the subspace `Pos q` of the q-shuffle algebra spanned by the iterated
products of letters: `E_i` is the q-shuffle multiplication by the letter `i` on the left, and `F_i` is a combination of
the operators that remove a first or a last letter `i`; this depends on a parameter `l`. Letting the intertwining
relation of the quasi R-matrix for `F_i` act on `V^(j) (x) Pos q` and comparing two values of `l` gives a recursion for
the coefficient of a word `i w` in the evaluated quasi R-matrix, whose solution is a product along a lattice path. The
entries of the K-matrix are weighted sums of Catalan words with a prefix `x...x` and a suffix `y...y` removed, which is
the same product along the same path; it remains to compare the powers of `q`.
-/

namespace OMA.P
open OMA.S_arxiv_2512_00819_c2 TensorProduct

variable {k : Type*} [Field k]

noncomputable def X (q : k) (i : Letter) : Shuffle k →ₗ[k] Shuffle k :=
  Finsupp.linearCombination k (starWord q [i])

noncomputable def dL (i : Letter) : Shuffle k →ₗ[k] Shuffle k where
  toFun v := Finsupp.comapDomain (fun w => i :: w) v (by intro a _ b _ h; simpa using h)
  map_add' u v := by ext w; rfl
  map_smul' c v := by ext w; rfl

noncomputable def dR (i : Letter) : Shuffle k →ₗ[k] Shuffle k where
  toFun v := Finsupp.comapDomain (fun w => w ++ [i]) v (by intro a _ b _ h; simpa using h)
  map_add' u v := by ext w; rfl
  map_smul' c v := by ext w; rfl

def wtp (i : Letter) (w : List Letter) : ℤ := (w.map (pair i)).sum

noncomputable def Kh (q : k) (s : ℤ) (i : Letter) : Shuffle k →ₗ[k] Shuffle k :=
  Finsupp.linearCombination k (fun w => Finsupp.single w (q ^ (s * wtp i w)))

lemma dL_apply (i : Letter) (v : Shuffle k) (w) : dL i v w = v (i :: w) := rfl
lemma dR_apply (i : Letter) (v : Shuffle k) (w) : dR i v w = v (w ++ [i]) := rfl

lemma wtp_nil (i) : wtp i [] = 0 := rfl
lemma wtp_cons (i j w) : wtp i (j :: w) = pair i j + wtp i w := by simp [wtp]
lemma wtp_append (i j w) : wtp i (w ++ [j]) = wtp i w + pair i j := by simp [wtp]
lemma pair_symm (i j) : pair i j = pair j i := by cases i <;> cases j <;> rfl

lemma Kh_apply (q : k) (s i) (v : Shuffle k) (w) : Kh q s i v w = q ^ (s * wtp i w) * v w := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, mul_add]
  | single u c =>
    by_cases h : u = w
    · subst h; simp [Kh, mul_comm]
    · simp [Kh, Finsupp.single_apply, h]

lemma mapCons (a j : Letter) (f : Shuffle k) (w) :
    Finsupp.mapDomain (List.cons a) f (j :: w) = if a = j then f w else 0 := by
  by_cases h : a = j
  · subst h
    simp only [if_true]
    exact Finsupp.mapDomain_apply List.cons_injective f w
  · rw [if_neg h]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨u, hu⟩
    exact h (by simpa using (List.cons.inj hu).1)

lemma mapConsNil (a : Letter) (f : Shuffle k) :
    Finsupp.mapDomain (List.cons a) f [] = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨u, hu⟩
  simp at hu

lemma dL_single_nil (j : Letter) (c : k) : dL j (Finsupp.single [] c) = 0 := by
  ext w; simp [dL_apply, Finsupp.single_apply]

lemma dL_single_cons (j b : Letter) (u) (c : k) :
    dL j (Finsupp.single (b :: u) c) = if b = j then Finsupp.single u c else 0 := by
  ext w
  by_cases h : b = j
  · subst h; simp [dL_apply, Finsupp.single_apply]
  · simp [dL_apply, Finsupp.single_apply, h]

lemma starWord_one_nil (q : k) (i : Letter) : starWord q [i] [] = Finsupp.single [i] 1 := by
  rw [starWord]; simp

lemma starWord_nil (q : k) (v) : starWord q [] v = Finsupp.single v 1 := by
  rw [starWord]

lemma starWord_one_cons (q : k) (i b : Letter) (u) : starWord q [i] (b :: u) =
    Finsupp.single (i :: b :: u) 1 + q ^ pair b i • Finsupp.mapDomain (List.cons b) (starWord q [i] u) := by
  rw [starWord, starWord_nil]; simp

lemma X_single (q : k) (i : Letter) (u) (c : k) : X q i (Finsupp.single u c) = c • starWord q [i] u := by
  simp [X]

lemma X_nil (q : k) (i : Letter) (v : Shuffle k) : X q i v [] = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single u c =>
    rw [X_single]
    cases u with
    | nil => simp [starWord_one_nil]
    | cons b u => simp [starWord_one_cons, mapConsNil]

lemma X_cons (q : k) (i j : Letter) (v : Shuffle k) (w) :
    X q i v (j :: w) = (if i = j then v w else 0) + q ^ pair j i * X q i (dL j v) w := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, Finsupp.add_apply, hf, hg]
    split_ifs <;> ring
  | single u c =>
    rw [X_single]
    cases u with
    | nil =>
      rw [starWord_one_nil, dL_single_nil]
      by_cases h : i = j
      · subst h; simp [Finsupp.single_apply]
      · simp [Finsupp.single_apply, h]
    | cons b u =>
      rw [starWord_one_cons, dL_single_cons]
      simp only [Finsupp.smul_apply, Finsupp.add_apply, mapCons, Finsupp.single_apply, List.cons.injEq, smul_eq_mul]
      by_cases h : b = j
      · subst h
        simp only [if_true, X_single, Finsupp.smul_apply, smul_eq_mul]
        by_cases h2 : i = b
        · subst h2; simp only [if_true, true_and]; split_ifs <;> simp [mul_left_comm, mul_add]
        · simp [h2, mul_left_comm]
      · by_cases h2 : i = j <;> simp [h, h2]

lemma dL_X (q : k) (i j : Letter) (v : Shuffle k) :
    dL j (X q i v) = (if i = j then v else 0) + q ^ pair j i • X q i (dL j v) := by
  ext w
  rw [dL_apply, X_cons]
  by_cases h : i = j <;> simp [h]

lemma dL_dR (i j : Letter) (v : Shuffle k) : dL i (dR j v) = dR j (dL i v) := by ext w; rfl

lemma dL_Kh (q : k) (hq : q ≠ 0) (s i j) (v : Shuffle k) :
    dL j (Kh q s i v) = q ^ (s * pair i j) • Kh q s i (dL j v) := by
  ext w
  simp only [dL_apply, Kh_apply, wtp_cons, Finsupp.smul_apply, smul_eq_mul]
  rw [mul_add, zpow_add₀ hq]; ring

lemma dR_Kh (q : k) (hq : q ≠ 0) (s i j) (v : Shuffle k) :
    dR j (Kh q s i v) = q ^ (s * pair i j) • Kh q s i (dR j v) := by
  ext w
  simp only [dR_apply, Kh_apply, wtp_append, Finsupp.smul_apply, smul_eq_mul]
  rw [mul_add, zpow_add₀ hq]; ring

lemma Kh_X (q : k) (hq : q ≠ 0) (s i j) (v : Shuffle k) :
    Kh q s i (X q j v) = q ^ (s * pair i j) • X q j (Kh q s i v) := by
  ext w
  induction w generalizing v with
  | nil => simp [Kh_apply, X_nil]
  | cons b w ih =>
    have := ih (dL b v)
    simp only [Kh_apply, Finsupp.smul_apply, smul_eq_mul] at this
    simp only [Kh_apply, Finsupp.smul_apply, smul_eq_mul, X_cons, dL_Kh q hq, map_smul, wtp_cons]
    rw [mul_add s, zpow_add₀ hq, mul_add, mul_add]
    congr 1
    · by_cases h : j = b
      · subst h; simp; ring
      · simp [h]
    · linear_combination (q ^ (s * pair i b) * q ^ pair b j) * this

lemma dR_X (q : k) (hq : q ≠ 0) (i j : Letter) (v : Shuffle k) :
    dR j (X q i v) = X q i (dR j v) + if i = j then Kh q 1 i v else 0 := by
  ext w
  induction w generalizing v with
  | nil =>
    have : X q i v ([] ++ [j]) = _ := X_cons q i j v []
    rw [dR_apply, this, X_nil]
    by_cases h : i = j
    · subst h; simp [X_nil, Kh_apply, wtp_nil]
    · simp [h, X_nil]
  | cons b w ih =>
    have h1 := ih (dL b v)
    rw [dR_apply] at h1
    rw [dR_apply, List.cons_append, X_cons, h1, Finsupp.add_apply, Finsupp.add_apply, X_cons, dL_dR, dR_apply]
    by_cases h : i = j
    · subst h
      simp only [if_true, Kh_apply, wtp_cons, Finsupp.add_apply, dL_apply, one_mul]
      rw [zpow_add₀ hq, pair_symm b i]; ring
    · simp [h]

lemma Kh_Kh (q : k) (s s' i j) (v : Shuffle k) : Kh q s i (Kh q s' j v) = Kh q s' j (Kh q s i v) := by
  ext w; simp only [Kh_apply]; ring

lemma Kh_inv (q : k) (hq : q ≠ 0) (s i) (v : Shuffle k) : Kh q (-s) i (Kh q s i v) = v := by
  ext w; simp only [Kh_apply]; rw [← mul_assoc, ← zpow_add₀ hq]; simp

lemma rosso_cons (q : k) (i w) : rosso q (i :: w) = X q i (rosso q w) := by
  rw [rosso, S_arxiv_2512_00819_c2.star, Finsupp.sum_single_index]
  · simp [X, Finsupp.linearCombination_apply]
  · simp

lemma ext_dL (v : Shuffle k) (h0 : v [] = 0) (h : ∀ i, dL i v = 0) : v = 0 := by
  ext w
  cases w with
  | nil => simpa using h0
  | cons b w => have := congrArg (fun f => f w) (h b); simpa [dL_apply] using this

lemma lift_exists (q : k) {B : Type*} [Ring B] [Algebra k B] (g : Gen → B)
    (h1 : ∀ i, g (.K i) * g (.Kinv i) = 1) (h2 : ∀ i, g (.Kinv i) * g (.K i) = 1)
    (h3 : ∀ i j, g (.K i) * g (.K j) = g (.K j) * g (.K i))
    (h4 : ∀ i j, g (.K i) * g (.E j) = q ^ pair i j • (g (.E j) * g (.K i)))
    (h5 : ∀ i j, g (.K i) * g (.F j) = q ^ (-pair i j) • (g (.F j) * g (.K i)))
    (h6 : ∀ i, g (.E i) * g (.F i) - g (.F i) * g (.E i) = (q - q⁻¹)⁻¹ • (g (.K i) - g (.Kinv i)))
    (h7 : ∀ i j, i ≠ j → g (.E i) * g (.F j) = g (.F j) * g (.E i))
    (h8 : ∀ i j, i ≠ j → serre q (g (.E i)) (g (.E j)) = 0)
    (h9 : ∀ i j, i ≠ j → serre q (g (.F i)) (g (.F j)) = 0) :
    ∃ π : Uq q →ₐ[k] B, ∀ x, π (gen q x) = g x := by
  have hser : ∀ a b : FreeAlgebra k Gen, (FreeAlgebra.lift k g) (serre q a b) =
      serre q ((FreeAlgebra.lift k g) a) ((FreeAlgebra.lift k g) b) := by
    intro a b; simp [serre]
  refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, ?_⟩, ?_⟩
  · intro x y hxy
    induction hxy with
    | KKinv i => simpa [fr] using h1 i
    | KinvK i => simpa [fr] using h2 i
    | KK i j => simpa [fr] using h3 i j
    | KE i j => simpa [fr] using h4 i j
    | KF i j => simpa [fr] using h5 i j
    | EF i => simpa [fr] using h6 i
    | EFne i j h => simpa [fr] using h7 i j h
    | serreE i j h => rw [hser]; simpa [fr] using h8 i j h
    | serreF i j h => rw [hser]; simpa [fr] using h9 i j h
  · intro x
    simp [gen, fr]

noncomputable def Fo (q l : k) (i : Letter) : Shuffle k →ₗ[k] Shuffle k :=
  (-(q - q⁻¹)⁻¹) • (l • dR i - l⁻¹ • (Kh q (-1) i).comp (dL i))

lemma Fo_apply (q l : k) (i) (v : Shuffle k) :
    Fo q l i v = (-(q - q⁻¹)⁻¹) • (l • dR i v - l⁻¹ • Kh q (-1) i (dL i v)) := rfl

lemma Kh_Fo (q l : k) (hq : q ≠ 0) (s i j) (v : Shuffle k) :
    Kh q s i (Fo q l j v) = q ^ (-(s * pair i j)) • Fo q l j (Kh q s i v) := by
  simp only [Fo_apply, map_smul, map_sub, dR_Kh q hq, dL_Kh q hq, Kh_Kh q (-1) s j i]
  rw [zpow_neg]
  have := zpow_ne_zero (s * pair i j) hq
  match_scalars <;> field_simp

lemma Fo_X (q l : k) (hq : q ≠ 0) (i j) (v : Shuffle k) :
    Fo q l j (X q i v) = X q i (Fo q l j v) -
      if i = j then (q - q⁻¹)⁻¹ • (l • Kh q 1 i v - l⁻¹ • Kh q (-1) i v) else 0 := by
  simp only [Fo_apply, dR_X q hq, dL_X, map_add, map_smul, map_sub, Kh_X q hq, neg_one_mul, zpow_neg]
  have hz := zpow_ne_zero (pair j i) hq
  by_cases h : i = j
  · subst h
    simp only [if_true]
    match_scalars <;> field_simp
  · simp only [if_neg h, map_zero]
    match_scalars <;> field_simp

lemma qnum3 (q : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) : qnum q 3 = q ^ 2 + 1 + (q ^ 2)⁻¹ := by
  have h : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hq2
  have h' : q - q⁻¹ ≠ 0 := by
    intro h0; apply h; field_simp at h0; linear_combination h0
  rw [qnum, div_eq_iff h', zpow_neg]
  norm_cast
  field_simp
  ring

noncomputable def SE (q : k) (i j : Letter) (v : Shuffle k) : Shuffle k :=
  X q i (X q i (X q i (X q j v))) - qnum q 3 • X q i (X q i (X q j (X q i v)))
    + qnum q 3 • X q i (X q j (X q i (X q i v))) - X q j (X q i (X q i (X q i v)))

lemma dL_SE (q : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (i j b : Letter) (hij : i ≠ j) (v : Shuffle k) :
    ∃ c : k, dL b (SE q i j v) = c • SE q i j (dL b v) := by
  refine ⟨q ^ (3 * pair b i + pair b j), ?_⟩
  simp only [SE, map_add, map_sub, map_smul, dL_X, qnum3 q hq hq2]
  cases i <;> cases j <;> cases b <;>
    first
    | exact absurd rfl hij
    | (simp only [pair, if_true, reduceCtorEq, if_false, map_zero, zero_add, zpow_neg, zpow_ofNat, map_add, map_smul]
       norm_num [zpow_neg, zpow_ofNat]
       match_scalars <;> field_simp <;> ring)

lemma SE_zero (q : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (i j : Letter) (hij : i ≠ j) (v : Shuffle k) :
    SE q i j v = 0 := by
  ext w
  induction w generalizing v with
  | nil => simp [SE, X_nil]
  | cons b w ih =>
    obtain ⟨c, hc⟩ := dL_SE q hq hq2 i j b hij v
    have := congrArg (fun f => f w) hc
    simp only [dL_apply, Finsupp.smul_apply, ih] at this
    simpa using this

noncomputable def SF (q l : k) (i j : Letter) (v : Shuffle k) : Shuffle k :=
  Fo q l i (Fo q l i (Fo q l i (Fo q l j v))) - qnum q 3 • Fo q l i (Fo q l i (Fo q l j (Fo q l i v)))
    + qnum q 3 • Fo q l i (Fo q l j (Fo q l i (Fo q l i v))) - Fo q l j (Fo q l i (Fo q l i (Fo q l i v)))

lemma SF_X (q l : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (i j b : Letter) (hij : i ≠ j) (v : Shuffle k) :
    SF q l i j (X q b v) = X q b (SF q l i j v) := by
  simp only [SF, map_add, map_sub, map_smul, Fo_X q l hq, qnum3 q hq hq2]
  cases i <;> cases j <;> cases b <;>
    first
    | exact absurd rfl hij
    | (simp only [if_true, reduceCtorEq, if_false, map_zero, sub_zero, map_sub, map_smul, Kh_Fo q l hq, pair]
       norm_num [zpow_neg, zpow_ofNat]
       match_scalars <;> field_simp <;> ring)

noncomputable def Pos (q : k) : Submodule k (Shuffle k) := Submodule.span k (Set.range (rosso q))

lemma rosso_mem (q : k) (w) : rosso q w ∈ Pos q := Submodule.subset_span ⟨w, rfl⟩

lemma P_le (q : k) (f : Shuffle k →ₗ[k] Shuffle k) (h : ∀ w, f (rosso q w) ∈ Pos q) :
    ∀ v ∈ Pos q, f v ∈ Pos q := by
  intro v hv
  have : Pos q ≤ (Pos q).comap f := Submodule.span_le.2 (by rintro _ ⟨w, rfl⟩; exact h w)
  exact this hv

lemma X_mem (q : k) (i) : ∀ v ∈ Pos q, X q i v ∈ Pos q :=
  P_le q _ fun w => by rw [← rosso_cons]; exact rosso_mem q _

lemma Kh_vac (q : k) (s i) : Kh q s i (rosso q []) = rosso q [] := by
  simp [rosso, Kh, wtp_nil]

lemma Kh_rosso (q : k) (hq : q ≠ 0) (s i) (w) : Kh q s i (rosso q w) = q ^ (s * wtp i w) • rosso q w := by
  induction w with
  | nil => simp [Kh_vac, wtp_nil]
  | cons b w ih => rw [rosso_cons, Kh_X q hq, ih, map_smul, smul_smul, ← zpow_add₀ hq, wtp_cons, mul_add]

lemma Kh_mem (q : k) (hq : q ≠ 0) (s i) : ∀ v ∈ Pos q, Kh q s i v ∈ Pos q :=
  P_le q _ fun w => by rw [Kh_rosso q hq]; exact Submodule.smul_mem _ _ (rosso_mem q _)

lemma Fo_vac (q l : k) (i) : Fo q l i (rosso q []) = 0 := by
  have h1 : dR i (rosso q []) = 0 := by ext w; simp [dR_apply, rosso]
  have h2 : dL i (rosso q []) = 0 := dL_single_nil i 1
  rw [Fo_apply, h1, h2]; simp

lemma Fo_mem (q l : k) (hq : q ≠ 0) (i) : ∀ v ∈ Pos q, Fo q l i v ∈ Pos q := by
  apply P_le
  intro w
  induction w with
  | nil => rw [Fo_vac]; exact Submodule.zero_mem _
  | cons b w ih =>
    rw [rosso_cons, Fo_X q l hq]
    refine Submodule.sub_mem _ (X_mem q b _ ih) ?_
    split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Kh_mem q hq _ _ _ (rosso_mem q w)))
        (Submodule.smul_mem _ _ (Kh_mem q hq _ _ _ (rosso_mem q w))))
    · exact Submodule.zero_mem _

lemma SF_zero (q l : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (i j : Letter) (hij : i ≠ j) :
    ∀ v ∈ Pos q, SF q l i j v = 0 := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    induction w with
    | nil => simp [SF, Fo_vac]
    | cons b w ih => rw [rosso_cons, SF_X q l hq hq2 i j b hij, ih, map_zero]
  | zero => simp [SF]
  | add x y _ _ hx hy =>
    have : SF q l i j (x + y) = SF q l i j x + SF q l i j y := by
      simp only [SF, map_add, smul_add]; abel
    rw [this, hx, hy, add_zero]
  | smul c x _ hx =>
    have : SF q l i j (c • x) = c • SF q l i j x := by
      simp only [SF, map_smul]; module
    rw [this, hx, smul_zero]

noncomputable def genM (q l : k) (hq : q ≠ 0) : Gen → Module.End k (Pos q)
  | .E i => (X q i).restrict (X_mem q i)
  | .F i => (Fo q l i).restrict (Fo_mem q l hq i)
  | .K i => l • (Kh q 1 i).restrict (Kh_mem q hq 1 i)
  | .Kinv i => l⁻¹ • (Kh q (-1) i).restrict (Kh_mem q hq (-1) i)

noncomputable instance endRing (q : k) : Ring (Module.End k (Pos q)) := @Module.End.instRing k (Pos q) _ _ _

lemma repM (q l : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (hl : l ≠ 0) :
    ∃ π : Uq q →ₐ[k] Module.End k (Pos q), ∀ x, π (gen q x) = genM q l hq x := by
  refine lift_exists (B := Module.End k (Pos q)) q (genM q l hq) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    ext1 v; apply Subtype.ext
    have := Kh_inv q hq (-1) i v.1
    rw [neg_neg] at this
    simp [genM, Module.End.mul_apply, this, smul_smul, hl]
  · intro i
    ext1 v; apply Subtype.ext
    simp [genM, Module.End.mul_apply, Kh_inv q hq 1 i v.1, smul_smul, hl]
  · intro i j
    ext1 v; apply Subtype.ext
    simp [genM, Module.End.mul_apply, Kh_Kh q 1 1 i j v.1]
  · intro i j
    ext1 v; apply Subtype.ext
    simp [genM, Module.End.mul_apply, Kh_X q hq 1 i j v.1, smul_comm l]
  · intro i j
    ext1 v; apply Subtype.ext
    simp [genM, Module.End.mul_apply, Kh_Fo q l hq 1 i j v.1, smul_comm l]
  · intro i
    ext1 v; apply Subtype.ext
    change X q i (Fo q l i v.1) - Fo q l i (X q i v.1) =
      (q - q⁻¹)⁻¹ • (l • Kh q 1 i v.1 - l⁻¹ • Kh q (-1) i v.1)
    rw [Fo_X q l hq, if_pos rfl, sub_sub_cancel]
  · intro i j h
    ext1 v; apply Subtype.ext
    simp [genM, Module.End.mul_apply, Fo_X q l hq i j v.1, h]
  · intro i j h
    ext1 v; apply Subtype.ext
    have := SE_zero q hq hq2 i j h v.1
    exact this
  · intro i j h
    ext1 v; apply Subtype.ext
    have := SF_zero q l hq hq2 i j h v.1 v.2
    exact this

noncomputable def upM (q : k) (N : ℕ) (c : k) : Matrix (Fin (N + 1)) (Fin (N + 1)) k :=
  Matrix.of fun i h => if (i : ℕ) = h + 1 then c * qnum q ((N : ℤ) - (h : ℤ)) else 0
noncomputable def dnM (q : k) (N : ℕ) (c : k) : Matrix (Fin (N + 1)) (Fin (N + 1)) k :=
  Matrix.of fun i h => if (i : ℕ) + 1 = h then c * qnum q (h : ℤ) else 0

def ev (k : Type*) [Field k] (N : ℕ) (h : ℤ) : Fin (N + 1) → k := fun i => if (i : ℤ) = h then 1 else 0

noncomputable def fa (q : k) (N : ℕ) (h : ℤ) : k := if h = -1 then 0 else qnum q (N - h)
noncomputable def ga (q : k) (N : ℕ) (h : ℤ) : k := if h = N + 1 then 0 else qnum q h

lemma mulVec_ev_coe {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) k) (j i : Fin (N + 1)) :
    (M.mulVec (ev k N (j : ℤ))) i = M i j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp [ev]
  · intro b _ hb
    have : ((b : ℕ) : ℤ) ≠ (j : ℕ) := by
      intro h; apply hb; ext; exact_mod_cast h
    simp only [ev, if_neg this, mul_zero]
  · simp

lemma ev_out {N : ℕ} {h : ℤ} (hh : h < 0 ∨ (N : ℤ) < h) : ev k N h = 0 := by
  ext i
  have := i.2
  simp only [ev, Pi.zero_apply]
  rw [if_neg]; omega

lemma ev_cases (N : ℕ) (h : ℤ) : (∃ j : Fin (N + 1), h = (j : ℕ)) ∨ (h < 0 ∨ (N : ℤ) < h) := by
  by_cases h1 : 0 ≤ h ∧ h ≤ N
  · left; exact ⟨⟨h.toNat, by omega⟩, by simp; omega⟩
  · right; omega

lemma up_ev (q : k) (N : ℕ) (c : k) (h : ℤ) :
    (upM q N c).mulVec (ev k N h) = (c * fa q N h) • ev k N (h + 1) := by
  rcases ev_cases N h with ⟨j, rfl⟩ | hh
  · ext i
    rw [mulVec_ev_coe]
    have h1 : ((j : ℕ) : ℤ) ≠ -1 := by omega
    by_cases h2 : (i : ℕ) = j + 1
    · have h3 : ((i : ℕ) : ℤ) = (j : ℕ) + 1 := by exact_mod_cast h2
      simp [upM, fa, ev, h2]
    · have h3 : ¬ ((i : ℕ) : ℤ) = (j : ℕ) + 1 := by exact_mod_cast h2
      simp only [upM, Matrix.of_apply, if_neg h2, ev, Pi.smul_apply, if_neg h3, smul_zero]
  · rw [ev_out hh, Matrix.mulVec_zero]
    by_cases h1 : h = -1
    · simp [fa, h1]
    · rw [ev_out (by omega), smul_zero]

lemma dn_ev (q : k) (N : ℕ) (c : k) (h : ℤ) :
    (dnM q N c).mulVec (ev k N h) = (c * ga q N h) • ev k N (h - 1) := by
  rcases ev_cases N h with ⟨j, rfl⟩ | hh
  · ext i
    rw [mulVec_ev_coe]
    have hj := j.2
    have h1 : ((j : ℕ) : ℤ) ≠ N + 1 := by omega
    by_cases h2 : (i : ℕ) + 1 = j
    · have h3 : ((i : ℕ) : ℤ) = (j : ℕ) - 1 := by omega
      simp only [dnM, Matrix.of_apply, if_pos h2, ga, if_neg h1, ev, Pi.smul_apply, if_pos h3, smul_eq_mul, mul_one]
    · have h3 : ¬ ((i : ℕ) : ℤ) = (j : ℕ) - 1 := by omega
      simp only [dnM, Matrix.of_apply, if_neg h2, ev, Pi.smul_apply, if_neg h3, smul_zero]
  · rw [ev_out hh, Matrix.mulVec_zero]
    by_cases h1 : h = N + 1
    · simp [ga, h1]
    · rw [ev_out (by omega), smul_zero]

lemma diag_ev (q : k) (N : ℕ) (d : ℤ → k) (h : ℤ) :
    (Matrix.diagonal (fun i : Fin (N + 1) => d (i : ℕ))).mulVec (ev k N h) = d h • ev k N h := by
  ext i
  rw [Matrix.mulVec_diagonal]
  by_cases h1 : ((i : ℕ) : ℤ) = h
  · subst h1; simp
  · simp [ev, h1]

lemma mat_ext {N : ℕ} {A B : Matrix (Fin (N + 1)) (Fin (N + 1)) k}
    (h : ∀ j : ℤ, A.mulVec (ev k N j) = B.mulVec (ev k N j)) : A = B := by
  ext i j
  rw [← mulVec_ev_coe A, ← mulVec_ev_coe B, h]

lemma qnum_zero (q : k) : qnum q 0 = 0 := by simp [qnum]

noncomputable def pq (q : k) (N : ℕ) (h : ℤ) : k := qnum q (N - h) * qnum q (h + 1)

lemma fa_ga (q : k) (N : ℕ) (h : ℤ) : fa q N h * ga q N (h + 1) = pq q N h := by
  by_cases h1 : h = -1
  · subst h1; simp [fa, pq, qnum_zero]
  · by_cases h2 : h = N
    · subst h2; simp [ga, pq, qnum_zero]
    · rw [fa, ga, if_neg h1, if_neg (by omega), pq]

lemma ga_fa (q : k) (N : ℕ) (h : ℤ) : fa q N (h - 1) * ga q N h = pq q N (h - 1) := by
  have := fa_ga q N (h - 1); rwa [sub_add_cancel] at this

lemma kap_ne (q : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) : q ^ 2 - 1 ≠ 0 ∧ q - q⁻¹ ≠ 0 := by
  have h : q ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hq2
  refine ⟨h, ?_⟩
  intro h0; apply h; field_simp at h0; linear_combination h0

lemma pq1 (q : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (N : ℕ) (h : ℤ) :
    pq q N h - pq q N (h - 1) = qnum q (N - 2 * h) := by
  obtain ⟨h1, h2⟩ := kap_ne q hq hq2
  have e1 : q - q⁻¹ = (q ^ 2 - 1) / q := by field_simp
  simp only [pq, qnum, e1, neg_sub, neg_add, sub_eq_add_neg, two_mul, neg_neg]
  simp only [zpow_add₀ hq, zpow_neg, zpow_one]
  have a1 := zpow_ne_zero h hq
  have a2 := zpow_ne_zero (N : ℤ) hq
  rw [← sub_eq_add_neg] at *
  generalize q ^ h = a at *
  generalize q ^ (N : ℤ) = b at *
  have h3 : q ^ 2 + -1 ≠ 0 := by rwa [← sub_eq_add_neg]
  field_simp
  ring

lemma pq3 (q : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (N : ℕ) (h : ℤ) :
    pq q N (h - 1) - qnum q 3 * pq q N h + qnum q 3 * pq q N (h + 1) - pq q N (h + 1 + 1) = 0 := by
  obtain ⟨h1, h2⟩ := kap_ne q hq hq2
  have e1 : q - q⁻¹ = (q ^ 2 - 1) / q := by field_simp
  rw [qnum3 q hq hq2]
  simp only [pq, qnum, e1, neg_sub, neg_add, sub_eq_add_neg, two_mul, neg_neg]
  simp only [zpow_add₀ hq, zpow_neg, zpow_one]
  have a1 := zpow_ne_zero h hq
  have a2 := zpow_ne_zero (N : ℤ) hq
  generalize q ^ h = a at *
  generalize q ^ (N : ℤ) = b at *
  have h3 : q ^ 2 + -1 ≠ 0 := by rwa [← sub_eq_add_neg]
  field_simp
  ring

lemma serre_up (q : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (N : ℕ) (c : k) :
    serre q (upM q N c) (dnM q N c) = 0 := by
  apply mat_ext
  intro h
  simp only [serre, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, up_ev, dn_ev,
    Matrix.mulVec_smul, smul_smul, sub_add_cancel, add_sub_cancel_right, Matrix.zero_mulVec]
  have h3 := pq3 q hq hq2 N h
  rw [← ga_fa q N h, ← fa_ga q N h, ← fa_ga q N (h + 1), ← fa_ga q N (h + 1 + 1)] at h3
  match_scalars
  linear_combination (c ^ 4 * fa q N h * fa q N (h + 1)) * h3

lemma serre_dn (q : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (N : ℕ) (c : k) :
    serre q (dnM q N c) (upM q N c) = 0 := by
  apply mat_ext
  intro h
  simp only [serre, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, up_ev, dn_ev,
    Matrix.mulVec_smul, smul_smul, sub_add_cancel, add_sub_cancel_right, Matrix.zero_mulVec]
  have h3 := pq3 q hq hq2 N (h - 1 - 1)
  simp only [sub_add_cancel] at h3
  rw [← fa_ga q N h, ← ga_fa q N h, ← ga_fa q N (h - 1), ← ga_fa q N (h - 1 - 1)] at h3
  match_scalars
  linear_combination (- c ^ 4 * ga q N h * ga q N (h - 1)) * h3

lemma repV (q z : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (hz : z ≠ 0) (N : ℕ) :
    ∃ π : Uq q →ₐ[k] Matrix (Fin (N + 1)) (Fin (N + 1)) k, ∀ x, π (gen q x) = evalGen q z N x := by
  have Fx : evalGen q z N (.F .x) = upM q N z := rfl
  have Fy : evalGen q z N (.F .y) = dnM q N z := rfl
  have Ex : evalGen q z N (.E .x) = dnM q N z⁻¹ := rfl
  have Ey : evalGen q z N (.E .y) = upM q N z⁻¹ := rfl
  have Kx : evalGen q z N (.K .x) = Matrix.diagonal fun h : Fin (N + 1) => q ^ ((N : ℤ) - 2 * ((h : ℕ) : ℤ)) := rfl
  have Ky : evalGen q z N (.K .y) = Matrix.diagonal fun h : Fin (N + 1) => q ^ (2 * ((h : ℕ) : ℤ) - (N : ℤ)) := rfl
  have Kx' : evalGen q z N (.Kinv .x) = Matrix.diagonal fun h : Fin (N + 1) => q ^ (2 * ((h : ℕ) : ℤ) - (N : ℤ)) := rfl
  have Ky' : evalGen q z N (.Kinv .y) = Matrix.diagonal fun h : Fin (N + 1) => q ^ ((N : ℤ) - 2 * ((h : ℕ) : ℤ)) := rfl
  have d1 := diag_ev q N (fun h => q ^ ((N : ℤ) - 2 * h))
  have d2 := diag_ev q N (fun h => q ^ (2 * h - (N : ℤ)))
  have key : ∀ h, fa q N h * ga q N (h + 1) - fa q N (h - 1) * ga q N h = qnum q (N - 2 * h) := by
    intro h; rw [fa_ga, ga_fa, pq1 q hq hq2]
  refine lift_exists q (evalGen q z N) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    cases i <;> simp only [Kx, Ky, Kx', Ky', Matrix.diagonal_mul_diagonal, ← zpow_add₀ hq] <;> simp
  · intro i
    cases i <;> simp only [Kx, Ky, Kx', Ky', Matrix.diagonal_mul_diagonal, ← zpow_add₀ hq] <;> simp
  · intro i j
    cases i <;> cases j <;> simp only [Kx, Ky, Matrix.diagonal_mul_diagonal, mul_comm]
  · intro i j
    cases i <;> cases j <;> (
      apply mat_ext; intro h
      simp only [Kx, Ky, Ex, Ey, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, up_ev, dn_ev, d1, d2,
        Matrix.mulVec_smul, smul_smul, pair]
      match_scalars
      simp only [mul_add, mul_sub, mul_one, neg_neg, zpow_add₀ hq, zpow_sub₀ hq, zpow_neg]
      field_simp)
  · intro i j
    cases i <;> cases j <;> (
      apply mat_ext; intro h
      simp only [Kx, Ky, Fx, Fy, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, up_ev, dn_ev, d1, d2,
        Matrix.mulVec_smul, smul_smul, pair]
      match_scalars
      simp only [mul_add, mul_sub, mul_one, neg_neg, zpow_add₀ hq, zpow_sub₀ hq, zpow_neg]
      field_simp)
  · intro i
    cases i
    · apply mat_ext; intro h
      simp only [Kx, Kx', Ex, Fx, Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, up_ev, dn_ev, d1, d2,
        Matrix.mulVec_smul, smul_smul, sub_add_cancel, add_sub_cancel_right]
      have := key h
      rw [qnum, neg_sub, div_eq_inv_mul] at this
      match_scalars
      field_simp at this ⊢
      linear_combination this
    · apply mat_ext; intro h
      simp only [Ky, Ky', Ey, Fy, Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, up_ev, dn_ev, d1, d2,
        Matrix.mulVec_smul, smul_smul, sub_add_cancel, add_sub_cancel_right]
      have := key h
      rw [qnum, neg_sub, div_eq_inv_mul] at this
      match_scalars
      field_simp at this ⊢
      linear_combination -this
  · intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · rw [Ex, Fy]
      apply mat_ext; intro h
      simp only [← Matrix.mulVec_mulVec, up_ev, dn_ev, Matrix.mulVec_smul, smul_smul]
      match_scalars; ring
    · rw [Ey, Fx]
      apply mat_ext; intro h
      simp only [← Matrix.mulVec_mulVec, up_ev, dn_ev, Matrix.mulVec_smul, smul_smul]
      match_scalars; ring
    · exact absurd rfl hij
  · intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · rw [Ex, Ey]; exact serre_dn q hq hq2 N _
    · rw [Ex, Ey]; exact serre_up q hq hq2 N _
    · exact absurd rfl hij
  · intro i j hij
    cases i <;> cases j
    · exact absurd rfl hij
    · rw [Fx, Fy]; exact serre_up q hq hq2 N _
    · rw [Fx, Fy]; exact serre_dn q hq hq2 N _
    · exact absurd rfl hij

noncomputable def vac (q : k) : Pos q := ⟨rosso q [], rosso_mem q []⟩

noncomputable def Phi (q : k) {N : ℕ} (πV : Uq q →ₐ[k] Matrix (Fin (N + 1)) (Fin (N + 1)) k)
    (πM : Uq q →ₐ[k] Module.End k (Pos q)) (i j : Fin (N + 1)) : Uq q ⊗[k] Uq q →ₗ[k] Shuffle k :=
  TensorProduct.lift (LinearMap.mk₂ k (fun a b => (πV a i j) • ((πM b) (vac q)).1)
    (by intro a b c; simp [add_smul]) (by intro a b c; simp [smul_smul]) (by intro a b c; simp)
    (by intro a b c; simp [smul_smul, mul_comm]))

lemma Phi_tmul (q : k) {N : ℕ} (πV : Uq q →ₐ[k] Matrix (Fin (N + 1)) (Fin (N + 1)) k)
    (πM : Uq q →ₐ[k] Module.End k (Pos q)) (i j : Fin (N + 1)) (a b : Uq q) :
    Phi q πV πM i j (a ⊗ₜ[k] b) = (πV a i j) • ((πM b) (vac q)).1 := by
  simp [Phi]

noncomputable def Lo (q z : k) (N n : ℕ) (c : List Letter → List Letter → k) (i j : Fin (N + 1)) : Shuffle k :=
  ∑ u ∈ words n, ∑ v ∈ words n, (c u v * evalF q z N u i j) • rosso q v

lemma monoF_V (q z : k) {N : ℕ} (πV : Uq q →ₐ[k] Matrix (Fin (N + 1)) (Fin (N + 1)) k)
    (hV : ∀ x, πV (gen q x) = evalGen q z N x) (u) : πV (monoF q u) = evalF q z N u := by
  simp [monoF, evalF, map_list_prod, Function.comp_def, hV]

lemma monoE_M (q l : k) (hq : q ≠ 0) (πM : Uq q →ₐ[k] Module.End k (Pos q))
    (hM : ∀ x, πM (gen q x) = genM q l hq x) (v) : ((πM (monoE q v)) (vac q)).1 = rosso q v := by
  induction v with
  | nil => simp [monoE, vac]
  | cons b v ih =>
    have : monoE q (b :: v) = gen q (.E b) * monoE q v := by simp [monoE]
    rw [this, map_mul, hM, Module.End.mul_apply, rosso_cons, ← ih]
    rfl

lemma rec_l (q z l : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (hz : z ≠ 0) (hl : l ≠ 0) (N : ℕ)
    (Theta : ℕ → Uq q ⊗[k] Uq q) (hT : IsQuasiR q Theta) (n : ℕ) (c c' : List Letter → List Letter → k)
    (hc : IsExpansion q n c (Theta n)) (hc' : IsExpansion q (n + 1) c' (Theta (n + 1)))
    (p : Letter) (i j : Fin (N + 1)) :
    l⁻¹ • ∑ m, evalGen q z N (.F p) m j • Lo q z N n c i m =
      Fo q l p (Lo q z N (n + 1) c' i j) +
        l • Kh q 1 p (∑ m, evalGen q z N (.F p) i m • Lo q z N n c m j) := by
  obtain ⟨πV, hV⟩ := repV q z hq hq2 hz N
  obtain ⟨πM, hM⟩ := repM q l hq hq2 hl
  have h := congrArg (Phi q πV πM i j) (hT.intertwineF n p)
  have hE := monoE_M q l hq πM hM
  have t1 : ∀ v, ((πM (monoE q v) * πM (gen q (.F p))) (vac q)).1 = 0 := by
    intro v
    rw [hM, Module.End.mul_apply]
    have : genM q l hq (.F p) (vac q) = 0 := Subtype.ext (Fo_vac q l p)
    rw [this, map_zero]; rfl
  have t2 : ∀ v, ((πM (monoE q v) * πM (gen q (.Kinv p))) (vac q)).1 = l⁻¹ • rosso q v := by
    intro v
    rw [hM, Module.End.mul_apply]
    have : genM q l hq (.Kinv p) (vac q) = l⁻¹ • vac q := by
      apply Subtype.ext
      change l⁻¹ • Kh q (-1) p (rosso q []) = l⁻¹ • rosso q []
      rw [Kh_vac]
    rw [this, map_smul, Submodule.coe_smul, hE]
  have t3 : ∀ v, ((πM (gen q (.F p)) * πM (monoE q v)) (vac q)).1 = Fo q l p (rosso q v) := by
    intro v
    rw [hM, Module.End.mul_apply, ← hE v]
    rfl
  have t4 : ∀ v, ((πM (gen q (.K p)) * πM (monoE q v)) (vac q)).1 = l • Kh q 1 p (rosso q v) := by
    intro v
    rw [hM, Module.End.mul_apply, ← hE v]
    rfl
  rw [hc.2, hc'.2] at h
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
    map_add, map_sum, map_smul, Phi_tmul, t1, t2, t3, t4, smul_zero, Finset.sum_const_zero, zero_add, mul_one,
    one_mul, map_mul, hV, monoF_V q z πV hV, Matrix.mul_apply] at h
  have e1 : l⁻¹ • ∑ m, evalGen q z N (.F p) m j • Lo q z N n c i m =
      ∑ u ∈ words n, ∑ v ∈ words n, c u v • (∑ m, evalF q z N u i m * evalGen q z N (.F p) m j) • l⁻¹ • rosso q v := by
    simp only [Lo, Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [smul_smul]; congr 1; ring
  have e2 : Fo q l p (Lo q z N (n + 1) c' i j) =
      ∑ u ∈ words (n + 1), ∑ v ∈ words (n + 1), c' u v • evalF q z N u i j • Fo q l p (rosso q v) := by
    simp only [Lo, map_sum, map_smul, smul_smul]
  have e3 : l • Kh q 1 p (∑ m, evalGen q z N (.F p) i m • Lo q z N n c m j) =
      ∑ u ∈ words n, ∑ v ∈ words n, c u v • (∑ m, evalGen q z N (.F p) i m * evalF q z N u m j) •
        l • Kh q 1 p (rosso q v) := by
    simp only [Lo, map_sum, map_smul, Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun m _ => ?_
    simp only [smul_smul]; congr 1; ring
  rw [e1, e2, e3]
  exact h

lemma recL [CharZero k] (q z : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (hz : z ≠ 0) (N : ℕ)
    (Theta : ℕ → Uq q ⊗[k] Uq q) (hT : IsQuasiR q Theta) (n : ℕ) (c c' : List Letter → List Letter → k)
    (hc : IsExpansion q n c (Theta n)) (hc' : IsExpansion q (n + 1) c' (Theta (n + 1)))
    (p : Letter) (i j : Fin (N + 1)) :
    dL p (Lo q z N (n + 1) c' i j) =
      (q - q⁻¹) • Kh q 1 p (∑ m, evalGen q z N (.F p) m j • Lo q z N n c i m) := by
  have h1 := rec_l q z 1 hq hq2 hz one_ne_zero N Theta hT n c c' hc hc' p i j
  have h2 := rec_l q z 2 hq hq2 hz two_ne_zero N Theta hT n c c' hc hc' p i j
  have hk := (kap_ne q hq hq2).2
  rw [Fo_apply] at h1 h2
  generalize ∑ m, evalGen q z N (.F p) m j • Lo q z N n c i m = A at *
  generalize Kh q 1 p (∑ m, evalGen q z N (.F p) i m • Lo q z N n c m j) = B at *
  generalize dR p (Lo q z N (n + 1) c' i j) = R at *
  have h3 : A = (q - q⁻¹)⁻¹ • Kh q (-1) p (dL p (Lo q z N (n + 1) c' i j)) := by
    generalize Kh q (-1) p (dL p (Lo q z N (n + 1) c' i j)) = D at *
    ext w
    have h1' := congrArg (fun f => f w) h1
    have h2' := congrArg (fun f => f w) h2
    simp only [Finsupp.smul_apply, Finsupp.add_apply, Finsupp.sub_apply, smul_eq_mul, inv_one, one_mul] at h1' h2' ⊢
    linear_combination (4 / 3 : k) * h1' - (2 / 3 : k) * h2'
  rw [h3, map_smul, smul_smul, mul_inv_cancel₀ hk, one_smul]
  have := Kh_inv q hq (-1) p (dL p (Lo q z N (n + 1) c' i j))
  rw [neg_neg] at this
  exact this.symm

def ht (w : List Letter) : ℤ := (w.map bar).sum
def Sw : List Letter → ℤ
  | [] => 0
  | i :: w => wtp i w + Sw w
noncomputable def Wt (q : k) (N : ℕ) : ℤ → List Letter → k
  | _, [] => 1
  | h, .x :: w => qnum q (N - h) * Wt q N (h + 1) w
  | h, .y :: w => qnum q h * Wt q N (h - 1) w

lemma ht_cons (a w) : ht (a :: w) = bar a + ht w := by simp [ht]
lemma ht_append (u w) : ht (u ++ w) = ht u + ht w := by simp [ht]

lemma mem_words (n : ℕ) (w : List Letter) : w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a w => cases a <;> simp [words, ih]

lemma sum_Fx (q z : k) (N : ℕ) (j : Fin (N + 1)) (g : ℤ → k) :
    ∑ m : Fin (N + 1), evalGen q z N (.F .x) m j * g (m : ℕ) = z * qnum q (N - (j : ℕ)) * g ((j : ℕ) + 1) := by
  by_cases hj : (j : ℕ) < N
  · rw [Finset.sum_eq_single (⟨j + 1, by omega⟩ : Fin (N + 1))]
    · simp [evalGen]
    · intro b _ hb
      have : ¬ (b : ℕ) = j + 1 := fun h => hb (Fin.ext h)
      simp [evalGen, this]
    · simp
  · have h1 : (j : ℕ) = N := by omega
    rw [Finset.sum_eq_zero, h1]
    · simp [qnum_zero]
    · intro b _
      have : ¬ (b : ℕ) = j + 1 := by omega
      simp [evalGen, this]

lemma sum_Fy (q z : k) (N : ℕ) (j : Fin (N + 1)) (g : ℤ → k) :
    ∑ m : Fin (N + 1), evalGen q z N (.F .y) m j * g (m : ℕ) = z * qnum q (j : ℕ) * g ((j : ℕ) - 1) := by
  by_cases hj : 0 < (j : ℕ)
  · rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin (N + 1))]
    · have h1 : (j : ℕ) - 1 + 1 = j := by omega
      have h2 : (((j : ℕ) - 1 : ℕ) : ℤ) = (j : ℕ) - 1 := by omega
      simp [evalGen, h1, h2]
    · intro b _ hb
      have : ¬ (b : ℕ) + 1 = j := fun h => hb (Fin.ext (by simp; omega))
      simp [evalGen, this]
    · simp
  · have h1 : (j : ℕ) = 0 := by omega
    rw [Finset.sum_eq_zero, h1]
    · simp [qnum_zero]
    · intro b _
      have : ¬ (b : ℕ) + 1 = j := by omega
      simp [evalGen, this]

lemma L_formula [CharZero k] (q z : k) (hq : q ≠ 0) (hq2 : q ^ 2 ≠ 1) (hz : z ≠ 0) (N : ℕ)
    (Theta : ℕ → Uq q ⊗[k] Uq q) (hT : IsQuasiR q Theta) (n : ℕ) : ∀ (c : List Letter → List Letter → k)
    (_ : IsExpansion q n c (Theta n)) (w : List Letter) (i j : Fin (N + 1)),
    Lo q z N n c i j w =
      if w.length = n ∧ ((j : ℕ) : ℤ) + ht w = (i : ℕ) then ((q - q⁻¹) * z) ^ n * q ^ Sw w * Wt q N (j : ℕ) w else 0 := by
  induction n with
  | zero =>
    intro c hc w i j
    obtain ⟨πV, hV⟩ := repV q z hq hq2 hz N
    obtain ⟨πM, hM⟩ := repM q 1 hq hq2 one_ne_zero
    have h := congrArg (Phi q πV πM i j) (hc.2.symm.trans hT.zero)
    have h1 : Lo q z N 0 c i j = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) k) i j • rosso q [] := by
      have h2 : Phi q πV πM i j 1 = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) k) i j • rosso q [] := by
        rw [Algebra.TensorProduct.one_def, Phi_tmul, map_one, map_one]; rfl
      rw [← h2, ← h]
      simp only [Lo, map_sum, map_smul, Phi_tmul, monoF_V q z πV hV, monoE_M q 1 hq πM hM, smul_smul]
    rw [h1]
    cases w with
    | nil =>
      by_cases hij : i = j
      · subst hij; simp [rosso, ht, Sw, Wt]
      · have h3 : ¬ ((j : ℕ) : ℤ) = (i : ℕ) := fun h => hij (Fin.ext (by exact_mod_cast h.symm))
        simp [ht, hij, h3]
    | cons a w => simp [rosso]
  | succ n ih =>
    intro c' hc' w i j
    obtain ⟨c, hc⟩ := hT.homogeneous n
    cases w with
    | nil =>
      rw [if_neg (by simp)]
      simp only [Lo, Finsupp.finset_sum_apply, Finsupp.smul_apply]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v hv => ?_
      rw [mem_words] at hv
      cases v with
      | nil => simp at hv
      | cons b v => rw [rosso_cons, X_nil, smul_zero]
    | cons p w =>
      have h := congrArg (fun f => f w) (recL q z hq hq2 hz N Theta hT n c c' hc hc' p i j)
      simp only [dL_apply, Finsupp.smul_apply, Kh_apply, Finsupp.finset_sum_apply, smul_eq_mul, ih c hc] at h
      rw [h]
      cases p with
      | x =>
        have h5 := sum_Fx q z N j (fun m : ℤ => if w.length = n ∧ m + ht w = (i : ℕ) then
          ((q - q⁻¹) * z) ^ n * q ^ Sw w * Wt q N m w else 0)
        rw [h5, ht_cons, List.length_cons]
        have e : (((j : ℕ) : ℤ) + 1 + ht w = (i : ℕ)) ↔ (((j : ℕ) : ℤ) + (bar .x + ht w) = (i : ℕ)) := by
          simp only [bar, add_assoc]
        by_cases hh : w.length = n ∧ ((j : ℕ) : ℤ) + 1 + ht w = (i : ℕ)
        · rw [if_pos hh, if_pos ⟨by omega, e.1 hh.2⟩, Wt, Sw, zpow_add₀ hq, one_mul]; ring
        · rw [if_neg hh, if_neg (fun h' => hh ⟨by omega, e.2 h'.2⟩)]; ring
      | y =>
        have h5 := sum_Fy q z N j (fun m : ℤ => if w.length = n ∧ m + ht w = (i : ℕ) then
          ((q - q⁻¹) * z) ^ n * q ^ Sw w * Wt q N m w else 0)
        rw [h5, ht_cons, List.length_cons]
        have e : (((j : ℕ) : ℤ) - 1 + ht w = (i : ℕ)) ↔ (((j : ℕ) : ℤ) + (bar .y + ht w) = (i : ℕ)) := by
          simp only [bar]; constructor <;> intro h <;> linarith
        by_cases hh : w.length = n ∧ ((j : ℕ) : ℤ) - 1 + ht w = (i : ℕ)
        · rw [if_pos hh, if_pos ⟨by omega, e.1 hh.2⟩, Wt, Sw, zpow_add₀ hq, one_mul]; ring
        · rw [if_neg hh, if_neg (fun h' => hh ⟨by omega, e.2 h'.2⟩)]; ring

lemma stripX_iter (m : ℕ) (v : Shuffle k) (w) : stripX^[m] v w = v (List.replicate m .x ++ w) := by
  induction m generalizing v w with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    change v (Letter.x :: (List.replicate m .x ++ w)) = _
    rw [List.replicate_succ, List.cons_append]

lemma stripY_iter (m : ℕ) (v : Shuffle k) (w) : stripY^[m] v w = v (w ++ List.replicate m .y) := by
  induction m generalizing v w with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    change v ((w ++ List.replicate m .y) ++ [Letter.y]) = _
    rw [List.replicate_succ', List.append_assoc]

lemma catWeight_x (q : k) (m h : ℤ) (w) : catWeight q m h (.x :: w) = qnum q (h + m) * catWeight q m (h + 1) w := by
  simp [catWeight, bar]

lemma catWeight_y (q : k) (m h : ℤ) (w) : catWeight q m h (.y :: w) = qnum q h * catWeight q m (h - 1) w := by
  simp [catWeight, bar, sub_eq_add_neg]

open Classical in
lemma cat_if (q : k) (m : ℤ) (w : List Letter) (h : ℤ) (hh : 0 ≤ h) :
    (if IsCatalanFrom h w then catWeight q m h w else 0) = if h + ht w = 0 then catWeight q m h w else 0 := by
  induction w generalizing h with
  | nil => by_cases h0 : h = 0 <;> simp [IsCatalanFrom, ht, h0]
  | cons a w ih =>
    by_cases h1 : 0 ≤ h + bar a
    · have := ih (h + bar a) h1
      rw [ht_cons, ← add_assoc]
      have e : IsCatalanFrom h (a :: w) ↔ IsCatalanFrom (h + bar a) w := by
        simp [IsCatalanFrom, h1]
      simp only [e, catWeight]
      have h2 := congrArg (fun t => qnum q (h + m * ((bar a + 1) / 2)) * t) this
      simpa only [mul_ite, mul_zero] using h2
    · have h2 : a = .y := by
        cases a
        · simp [bar] at h1; omega
        · rfl
      subst h2
      have h3 : h = 0 := by simp [bar] at h1; omega
      subst h3
      simp [catWeight_y, qnum_zero]

lemma catDelta_apply (q : k) (m : ℤ) (n : ℕ) (w : List Letter) :
    catDelta q m n w = if w.length = 2 * n ∧ ht w = 0 then catWeight q m 0 w else 0 := by
  classical
  have h := cat_if q m w 0 le_rfl
  rw [zero_add] at h
  rw [catDelta, Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_filter, mem_words]
  by_cases h1 : w.length = 2 * n
  · simp only [h1, true_and]; convert h
  · simp [h1]

lemma qnum_ne (q : k) (hq : q ≠ 0) (hroot : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (n : ℕ) (hn : 0 < n) :
    qnum q (n : ℤ) ≠ 0 := by
  have hk := (kap_ne q hq (hroot 2 two_pos)).2
  rw [qnum]
  refine div_ne_zero ?_ hk
  intro h
  apply hroot (2 * n) (by omega)
  have h1 : q ^ (n : ℤ) = q ^ (-(n : ℤ)) := sub_eq_zero.1 h
  rw [zpow_neg, zpow_natCast] at h1
  have h2 := pow_ne_zero n hq
  field_simp at h1
  rw [mul_comm, pow_mul]; exact h1

lemma qnum_neg (q : k) (n : ℤ) : qnum q (-n) = - qnum q n := by
  simp only [qnum, neg_neg]; ring

lemma qfact_succ (q : k) (n : ℕ) : qfact q (n + 1) = qfact q n * qnum q ((n : ℤ) + 1) := by
  simp [qfact, Finset.prod_range_succ]

lemma qfact_ne (q : k) (hq : q ≠ 0) (hroot : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (n : ℕ) : qfact q n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  have := qnum_ne q hq hroot (i + 1) (by omega)
  exact_mod_cast this

lemma cat_xs (q : k) (hq : q ≠ 0) (hroot : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (N b : ℕ) (hb : b ≤ N) (u) :
    catWeight q (-(N : ℤ)) 0 (List.replicate b .x ++ u) * qfact q (N - b) =
      (-1) ^ b * qfact q N * catWeight q (-(N : ℤ)) b u := by
  induction b generalizing u with
  | zero => simp [mul_comm]
  | succ b ih =>
    have h := ih (by omega) (.x :: u)
    have e : N - b = (N - (b + 1)) + 1 := by omega
    have e2 : ((N - (b + 1) : ℕ) : ℤ) + 1 = ((N - b : ℕ) : ℤ) := by omega
    have e3 : (b : ℤ) + -(N : ℤ) = -((N - b : ℕ) : ℤ) := by omega
    rw [e, qfact_succ, e2, catWeight_x, e3, qnum_neg] at h
    have hne := qnum_ne q hq hroot (N - b) (by omega)
    have e4 : List.replicate (b + 1) Letter.x ++ u = List.replicate b .x ++ (.x :: u) := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [e4]
    apply mul_right_cancel₀ hne
    push_cast
    rw [pow_succ]
    linear_combination h

lemma cat_ys (q : k) (m : ℤ) (b : ℕ) : catWeight q m b (List.replicate b .y) = qfact q b := by
  induction b with
  | zero => simp [catWeight, qfact]
  | succ b ih =>
    rw [List.replicate_succ, catWeight_y, qfact_succ]
    push_cast
    rw [add_sub_cancel_right, ih, mul_comm]

lemma cat_append (q : k) (m h : ℤ) (w u) :
    catWeight q m h (w ++ u) = catWeight q m h w * catWeight q m (h + ht w) u := by
  induction w generalizing h with
  | nil => simp [catWeight, ht]
  | cons a w ih => rw [List.cons_append, catWeight, catWeight, ih, ht_cons, add_assoc, mul_assoc]

def nx : List Letter → ℕ
  | [] => 0
  | .x :: w => nx w + 1
  | .y :: w => nx w

lemma ht_nx (w) : ht w = 2 * nx w - w.length := by
  induction w with
  | nil => simp [ht, nx]
  | cons a w ih => cases a <;> simp only [ht_cons, ih, nx, bar, List.length_cons] <;> push_cast <;> ring

lemma cat_Wt (q : k) (N : ℕ) (h : ℤ) (w) :
    catWeight q (-(N : ℤ)) h w = (-1) ^ nx w * Wt q N h w := by
  induction w generalizing h with
  | nil => simp [catWeight, nx, Wt]
  | cons a w ih =>
    cases a
    · rw [catWeight_x, ih, nx, Wt, show h + -(N : ℤ) = -(N - h) by ring, qnum_neg, pow_succ]; ring
    · rw [catWeight_y, ih, nx, Wt]; ring

lemma ht_reps (b c : ℕ) (w) : ht (List.replicate b .x ++ (w ++ List.replicate c .y)) = b + ht w - c := by
  rw [ht_append, ht_append]
  simp [ht, bar]; ring

/-- the coefficient of a word in the stripped weighted Catalan sum -/
lemma strip_coeff (q : k) (hq : q ≠ 0) (hroot : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (N a b m : ℕ) (hb : b ≤ N) (w) :
    (-1) ^ m * stripX^[b] (stripY^[N - a] (catDelta q (-(N : ℤ)) m)) w =
      if b + w.length + (N - a) = 2 * m ∧ (b : ℤ) + ht w = (N - a : ℕ) then
        qfact q N * (qfact q (N - b))⁻¹ * qfact q (N - a) * Wt q N b w else 0 := by
  rw [stripX_iter, stripY_iter, catDelta_apply, List.append_assoc, ht_reps]
  have e1 : (List.replicate b Letter.x ++ (w ++ List.replicate (N - a) Letter.y)).length = b + w.length + (N - a) := by
    simp; ring
  rw [e1]
  by_cases h : b + w.length + (N - a) = 2 * m ∧ (b : ℤ) + ht w = (N - a : ℕ)
  · rw [if_pos h, if_pos ⟨h.1, by rw [h.2, sub_self]⟩]
    have h1 := cat_xs q hq hroot N b hb (w ++ List.replicate (N - a) .y)
    rw [cat_append q _ (b : ℤ) w, h.2, cat_ys, cat_Wt q N (b : ℤ) w] at h1
    have h2 := qfact_ne q hq hroot (N - b)
    have h3 : m = b + nx w := by
      have := ht_nx w; have h4 := h.1; have h5 := h.2; omega
    have h4 : ((-1 : k) ^ b) * (-1) ^ b = 1 := by rw [← mul_pow]; simp
    have h5 : ((-1 : k) ^ nx w) * (-1) ^ nx w = 1 := by rw [← mul_pow]; simp
    apply mul_right_cancel₀ h2
    rw [mul_assoc, h1, h3, pow_add]
    field_simp
    linear_combination (qfact q N * Wt q N b w * qfact q (N - a)) * ((-1) ^ nx w * (-1) ^ nx w * h4 + h5)
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, by linarith [h'.2]⟩), mul_zero]

lemma kCoeff_apply (qh : k) (r : ℕ → k) (hq : qh ^ 2 ≠ 0) (hroot : ∀ n : ℕ, 0 < n → (qh ^ 2) ^ n ≠ 1) (N : ℕ) (n : ℤ)
    (a b : Fin (N + 1)) (w) :
    kCoeff qh r N n a b w = if (w.length : ℤ) = n ∧ ((b : ℕ) : ℤ) + ht w = (N - a : ℕ) then
        phi qh r N a b * (qfact (qh ^ 2) N * (qfact (qh ^ 2) (N - b))⁻¹ * qfact (qh ^ 2) (N - a) *
          Wt (qh ^ 2) N (b : ℕ) w) else 0 := by
  have ha := a.2
  have hb := b.2
  have hsc := fun m => strip_coeff (qh ^ 2) hq hroot N a b m (by omega) w
  by_cases hm : ∃ m : ℕ, 2 * (m : ℤ) + ((a : ℕ) : ℤ) - ((b : ℕ) : ℤ) - (N : ℤ) = n
  · obtain ⟨m, hm⟩ := hm
    rw [kCoeff, finsum_eq_single _ m, if_pos hm, mul_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
      smul_eq_mul, hsc m, mul_ite, mul_zero]
    · congr 1
      apply propext
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · intro m' hm'
      rw [if_neg]; omega
  · rw [kCoeff, finsum_congr (g := fun _ => 0), finsum_zero, if_neg]
    · rfl
    · rintro ⟨h1, h2⟩
      apply hm
      have := ht_nx w
      exact ⟨b + nx w, by push_cast; omega⟩
    · intro m'
      rw [if_neg]; exact fun h => hm ⟨m', h⟩

lemma Sw_eq (w) : Sw w = ht w ^ 2 - w.length := by
  have hw : ∀ i w, wtp i w = 2 * bar i * ht w := by
    intro i w
    induction w with
    | nil => simp [wtp, ht]
    | cons a w ih => rw [wtp_cons, ih, ht_cons]; cases i <;> cases a <;> simp [pair, bar] <;> ring
  induction w with
  | nil => simp [Sw, ht]
  | cons a w ih =>
    rw [Sw, ih, hw, ht_cons, List.length_cons]
    push_cast
    have : bar a ^ 2 = 1 := by cases a <;> simp [bar]
    linear_combination -this

lemma sqrtFact_sq (q : k) (r : ℕ → k) (hr : ∀ n : ℕ, r n ^ 2 = qnum q n) (n : ℕ) : sqrtFact r n ^ 2 = qfact q n := by
  rw [sqrtFact, qfact, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hr]; push_cast; rfl

lemma twoRho_eq (N h h' : ℤ) : twoRho N (N - h' + 1) (h + 1) =
    -(N * (N - 1) / 2) + 2 * (h' - h) ^ 2 + h * (N - h) + h' * (N - h') := by
  obtain ⟨t, ht⟩ := Int.even_mul_pred_self N
  have e1 : N * (N - 1) / 2 = t := by omega
  have e2 : (3 * N ^ 2 + 13 * N) / 2 = 3 * t + 8 * N := by
    have : 3 * N ^ 2 + 13 * N = 2 * (3 * t + 8 * N) := by linear_combination 3 * ht
    rw [this]; simp
  rw [twoRho, e1, e2]
  linear_combination -2 * ht

lemma dn_apply (q c : k) (N : ℕ) (v : Fin (N + 1) → k) (i : ℕ) (hi : i + 1 < N + 1) :
    (dnM q N c).mulVec v ⟨i, by omega⟩ = c * qnum q ((i + 1 : ℕ) : ℤ) * v ⟨i + 1, hi⟩ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (⟨i + 1, hi⟩ : Fin (N + 1))]
  · simp [dnM]
  · intro b _ hb
    have : ¬ i + 1 = (b : ℕ) := fun h => hb (Fin.ext h.symm)
    simp [dnM, this]
  · simp

lemma irred (q z : k) (hq : q ≠ 0) (hroot : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hz : z ≠ 0) (N : ℕ)
    (W : Submodule k (Fin (N + 1) → k)) (hW : ∀ g, ∀ v ∈ W, (evalGen q z N g).mulVec v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hbot
  have hdn : ∀ v ∈ W, (dnM q N z).mulVec v ∈ W := hW (.F .y)
  have hup : ∀ v ∈ W, (upM q N z).mulVec v ∈ W := hW (.F .x)
  have low : ∀ m : ℕ, ∀ v ∈ W, v ≠ 0 → (∀ i : Fin (N + 1), m < (i : ℕ) → v i = 0) → ev k N 0 ∈ W := by
    intro m
    induction m with
    | zero =>
      intro v hv hv0 hm
      have e : v = v 0 • ev k N 0 := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp [ev]
        · have h1 : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
          have h2 : ((i : ℕ) : ℤ) ≠ 0 := by exact_mod_cast h1
          rw [hm i (by omega)]; simp only [Pi.smul_apply, ev, if_neg h2, smul_zero]
      have h0 : v 0 ≠ 0 := by intro h; apply hv0; rw [e, h, zero_smul]
      have := W.smul_mem (v 0)⁻¹ hv
      rw [e] at this
      simpa [smul_smul, ev, h0] using this
    | succ m ih =>
      intro v hv hv0 hm
      by_cases hall : ∀ i : Fin (N + 1), m < (i : ℕ) → v i = 0
      · exact ih v hv hv0 hall
      · push Not at hall
        obtain ⟨i, hi, hvi⟩ := hall
        have hi1 : (i : ℕ) = m + 1 := by
          by_contra h; exact hvi (hm i (by omega))
        have hi2 := i.2
        refine ih _ (hdn v hv) ?_ ?_
        · intro h
          have h1 := congrFun h ⟨m, by omega⟩
          rw [dn_apply q z N v m (by omega)] at h1
          have h2 : (⟨m + 1, by omega⟩ : Fin (N + 1)) = i := Fin.ext hi1.symm
          rw [h2] at h1
          exact mul_ne_zero (mul_ne_zero hz (qnum_ne q hq hroot (m + 1) (by omega))) hvi h1
        · rintro ⟨l, hl⟩ hml
          simp only at hml
          by_cases h1 : l + 1 < N + 1
          · rw [dn_apply q z N v l h1, hm _ (by simp; omega), mul_zero]
          · rw [Matrix.mulVec, dotProduct]
            refine Finset.sum_eq_zero fun b _ => ?_
            have : ¬ l + 1 = (b : ℕ) := by have := b.2; omega
            simp [dnM, this]
  have h0 : ev k N 0 ∈ W := low N v hv hv0 (fun i hi => by have := i.2; omega)
  have hall : ∀ m : ℕ, m ≤ N → ev k N (m : ℤ) ∈ W := by
    intro m
    induction m with
    | zero => intro _; exact_mod_cast h0
    | succ m ih =>
      intro hm
      have h1 := hup _ (ih (by omega))
      rw [up_ev] at h1
      have h2 : fa q N (m : ℤ) ≠ 0 := by
        rw [fa, if_neg (by omega)]
        have := qnum_ne q hq hroot (N - m) (by omega)
        rwa [Nat.cast_sub (by omega)] at this
      have h3 := W.smul_mem (z * fa q N (m : ℤ))⁻¹ h1
      rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hz h2), one_smul] at h3
      exact_mod_cast h3
  rw [eq_top_iff]
  intro u _
  have e : u = ∑ i : Fin (N + 1), u i • ev k N ((i : ℕ) : ℤ) := by
    ext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [ev]
    · intro b _ hb
      have : ¬ ((j : ℕ) : ℤ) = (b : ℕ) := fun h => hb (Fin.ext (by exact_mod_cast h.symm))
      simp only [Pi.smul_apply, ev, if_neg this, smul_zero]
    · simp
  rw [e]
  exact W.sum_mem fun i _ => W.smul_mem _ (hall i (by omega))

lemma evalR_apply (qh z : k) (r : ℕ → k) (N n : ℕ) (c) (i h : Fin (N + 1)) :
    evalR qh z r N n c i h = (gauge qh r N i * (qh ^ 2) ^ (((i : ℕ) : ℤ) * ((N : ℤ) - ((i : ℕ) : ℤ))) *
      (gauge qh r N h)⁻¹) • Lo (qh ^ 2) z N n c i h := by
  simp only [evalR, xiInv, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Lo, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  congr 1; ring

end OMA.P

open OMA.S_arxiv_2512_00819_c2 OMA.P TensorProduct in
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_00819_c2.main := by
  intro k _ _ qh hq0 hroot r hr N hN
  have hq : qh ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hq2 : (qh ^ 2) ^ 2 ≠ 1 := hroot 2 two_pos
  have hk := (kap_ne (qh ^ 2) hq hq2).2
  have hs : ∀ n, sqrtFact r n ≠ 0 := by
    intro n h
    apply qfact_ne (qh ^ 2) hq hroot n
    rw [← sqrtFact_sq (qh ^ 2) r hr, h]; simp
  have hg : ∀ h, gauge qh r N h ≠ 0 := fun h =>
    mul_ne_zero (mul_ne_zero (hs _) (hs _)) (zpow_ne_zero _ hq0)
  refine ⟨fun z hz => ⟨repV (qh ^ 2) z hq hq2 hz N, irred (qh ^ 2) z hq hroot hz N⟩, hg, ?_, ?_⟩
  · intro Theta hT n c hc a b
    ext w
    have hz : qh ^ 2 / (qh ^ 2 - (qh ^ 2)⁻¹) ≠ 0 := div_ne_zero hq hk
    rw [kCoeff_apply qh r hq hroot, Finsupp.smul_apply, evalR_apply, Finsupp.smul_apply,
      L_formula (qh ^ 2) _ hq hq2 hz N Theta hT n c hc]
    have ha := a.2
    have hb := b.2
    have e1 : ((a.rev : Fin (N + 1)) : ℕ) = N - a := by rw [Fin.val_rev]; omega
    rw [e1]
    by_cases h : w.length = n ∧ ((b : ℕ) : ℤ) + ht w = (N - a : ℕ)
    · rw [if_pos h, if_pos ⟨by exact_mod_cast h.1, h.2⟩, mul_div_cancel₀ _ hk, Sw_eq, h.1]
      have e2 : ht w = (N - a : ℕ) - ((b : ℕ) : ℤ) := by linarith [h.2]
      have e3 : N - (N - (a : ℕ)) = a := by omega
      have e4 : (((a : ℕ) : ℤ)) = (N : ℤ) - ((N - a : ℕ) : ℤ) := by omega
      have e5 : twoRho N (((a : ℕ) : ℤ) + 1) (((b : ℕ) : ℤ) + 1) = -((N : ℤ) * (N - 1) / 2) +
          2 * (((N - a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) ^ 2 + ((b : ℕ) : ℤ) * (N - ((b : ℕ) : ℤ)) +
          ((N - a : ℕ) : ℤ) * (N - ((N - a : ℕ) : ℤ)) := by
        rw [e4]; exact twoRho_eq N (b : ℕ) (N - a : ℕ)
      simp only [phi, S_arxiv_2512_00819_c2.gauge, e1, e3, e5, e2, smul_eq_mul]
      rw [← sqrtFact_sq (qh ^ 2) r hr (N - b), ← sqrtFact_sq (qh ^ 2) r hr (N - a)]
      have f0 := qfact_ne (qh ^ 2) hq hroot N
      have f1 := hs a
      have f2 := hs b
      have f3 := hs (N - a)
      have f4 := hs (N - b)
      have g2 : ∀ m : ℤ, (qh ^ 2) ^ m = qh ^ (2 * m) := fun m => by
        rw [zpow_mul]; norm_cast
      have g3 : (qh ^ 2) ^ n = qh ^ (2 * (n : ℤ)) := by rw [← g2, zpow_natCast]
      rw [g3, g2, g2]
      generalize ((N - a : ℕ) : ℤ) = h' at *
      generalize (((b : ℕ)) : ℤ) = h0 at *
      generalize Wt (qh ^ 2) N h0 w = W
      generalize qfact (qh ^ 2) N = QN at *
      have key : qh ^ (-((N : ℤ) * (N - 1) / 2) + 2 * (h' - h0) ^ 2 + h0 * (N - h0) + h' * (N - h')) =
          qh ^ (-((N : ℤ) * (N - 1) / 2)) * (qh ^ (-(h' * ((N : ℤ) - h'))) * qh ^ (2 * (h' * ((N : ℤ) - h'))) *
            (qh ^ (-(h0 * ((N : ℤ) - h0))))⁻¹ * (qh ^ (2 * (n : ℤ)) * qh ^ (2 * ((h' - h0) ^ 2 - (n : ℤ))))) := by
        simp only [← zpow_neg, ← zpow_add₀ hq0]
        congr 1; ring
      rw [key]
      have z1 := zpow_ne_zero (-(h0 * ((N : ℤ) - h0))) hq0
      field_simp
    · rw [if_neg h, if_neg (fun h' => h ⟨by exact_mod_cast h'.1, h'.2⟩)]; simp
  · intro n hn a b
    ext w
    rw [kCoeff_apply qh r hq hroot, if_neg]
    · rfl
    · rintro ⟨h, _⟩; omega
