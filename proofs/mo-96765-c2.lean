import OMAStatements.S_mo_96765_c2
namespace PolynomialAction
open OMA.S_mo_96765_c2
noncomputable section
variable {n : ℕ}

theorem swap (u v : List (Letter n)) (a b : Letter n) :
    word (u ++ a :: b :: v) = sign a.1 b.1 • word (u ++ b :: a :: v) :=
  (Submodule.Quotient.eq _).2 <| Submodule.subset_span ⟨u,v,a,b,rfl⟩

def descend (F : List (Letter n) → Forms n)
    (h : ∀ u v (a b : Letter n), F (u ++ a :: b :: v) =
      sign a.1 b.1 • F (u ++ b :: a :: v)) : Op n :=
  (relations n).liftQ (Finsupp.linearCombination ℂ F) <| Submodule.span_le.2 <| by
    rintro _ ⟨u,v,a,b,rfl⟩
    simp [atom, h u v a b]

theorem descend_word (F : List (Letter n) → Forms n) (h) (w) : descend F h (word w) = F w :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

def M (a : Letter n) := descend (fun w => word (a :: w)) fun u v => swap (a :: u) v
theorem M_word (a : Letter n) (w) : M a (word w) = word (a :: w) := descend_word _ _ _

theorem onWords {S T : Op n} (h : ∀ w, S (word w) = T (word w)) : S = T :=
  Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun w => LinearMap.ext_ring (h w)

theorem MM (a b : Letter n) (f : Forms n) :
    M a (M b f) = sign a.1 b.1 • M b (M a f) :=
  DFunLike.congr_fun (show M a * M b = sign a.1 b.1 • (M b * M a) from
    onWords fun w => by simpa [M_word] using swap [] w a b) f

def diff (i : Letter n) : List (Letter n) → Forms n
  | [] => 0
  | a :: w => delta i a • word w + sign i.1 a.1 • M a (diff i w)

theorem sym (a b : Bool) : sign a b = sign b a := by cases a <;> cases b <;> rfl
theorem sq (a b : Bool) : sign a b * sign a b = 1 := by cases a <;> cases b <;> simp [sign]

theorem diffSwap (i : Letter n) (u v : List (Letter n)) (a b : Letter n) :
    diff i (u ++ a :: b :: v) = sign a.1 b.1 • diff i (u ++ b :: a :: v) := by
  induction u with
  | nil =>
    simp only [List.nil_append, diff, map_add, map_smul, M_word]
    rw [MM a b]
    have := sym b.1 a.1
    by_cases ha : i = a <;> by_cases hb : i = b <;> subst_vars <;>
      simp [delta, *, sq, smul_smul, smul_add, ← mul_assoc] <;> module
  | cons c u ih =>
    simp only [List.cons_append, diff, ih, map_smul]
    rw [swap u v a b]
    module

def P (i : Letter n) := descend (diff i) (diffSwap i)
theorem P_word (i : Letter n) (w) : P i (word w) = diff i w := descend_word _ _ _

theorem PM (i a : Letter n) (f : Forms n) :
    P i (M a f) = delta i a • f + sign i.1 a.1 • M a (P i f) :=
  DFunLike.congr_fun (show P i * M a = delta i a • 1 + sign i.1 a.1 • (M a * P i) from
    onWords fun w => by simp [M_word, P_word, diff]) f

theorem PP (i j : Letter n) (f : Forms n) :
    P i (P j f) = sign i.1 j.1 • P j (P i f) :=
  DFunLike.congr_fun (show P i * P j = sign i.1 j.1 • (P j * P i) from onWords fun w => by
    show P i (P j (word w)) = sign i.1 j.1 • P j (P i (word w))
    induction w with
    | nil => simp [P_word, diff]
    | cons a w ih =>
      simp only [← M_word, PM, map_add, map_smul, ih]
      clear ih
      have := sym j.1 a.1
      by_cases ha : j = a <;> by_cases hb : i = a <;> subst_vars <;>
        simp [delta, *, sq, smul_smul, smul_add, ← mul_assoc] <;> module) f

def R (a b : Letter n) : Op n := M a * P b

theorem act (a b c : Letter n) (f : Forms n) :
    R a b (M c f) = delta b c • M a f + sign (parity a b) c.1 • M c (R a b f) := by
  have e : sign (parity a b) c.1 = sign b.1 c.1 * sign a.1 c.1 := by
    unfold parity
    cases a.1 <;> cases b.1 <;> cases c.1 <;> simp [sign]
  simp [R, PM, MM a c, smul_smul, e]

theorem bracket (a b c e : Letter n) :
    R a b * R c e - sign (parity a b) (parity c e) • (R c e * R a b) =
      delta b c • R a e - (sign (parity a b) (parity c e) * delta e a) • R c b := by
  have coeff : sign b.1 c.1 * sign b.1 e.1 * sign a.1 c.1 =
      sign (parity a b) (parity c e) * sign e.1 a.1 := by
    unfold parity
    cases a.1 <;> cases b.1 <;> cases c.1 <;> cases e.1 <;> simp [sign]
  refine LinearMap.ext fun f => ?_
  simp [R, PM, PP b e, MM a c]
  linear_combination (norm := module) coeff • M c (M a (P e (P b f)))

abbrev B (n : ℕ) (p : Bool) := block (R (n := n)) p

theorem Bnil (p : Bool) : B n p (word []) = 0 := by
  simp [B, block, R, P_word, diff]

theorem BM (p q : Bool) (j : Fin n) (f : Forms n) :
    B n p (M (q,j) f) = (if (!p) = q then M (p,j) f else 0) +
      sign true q • M (q,j) (B n p f) := by
  cases p <;> cases q <;>
    simp [B, block, act, parity, delta, Finset.sum_add_distrib, Finset.smul_sum, ite_smul]

theorem Mdeg (a : Letter n) (k : ℕ) : degree n k ≤ (degree n (k+1)).comap (M a) :=
  Submodule.span_le.2 fun _ ⟨w, hw, e⟩ =>
    Submodule.subset_span ⟨a :: w, by simp [hw], by rw [e, M_word]⟩

theorem Bdeg (p : Bool) (w : List (Letter n)) :
    B n p (word w) ∈ degree n w.length := by
  induction w with
  | nil => simp [Bnil]
  | cons a w ih =>
    obtain ⟨q,j⟩ := a
    rw [← M_word, BM]
    refine add_mem ?_ (Submodule.smul_mem _ _ (Mdeg _ _ ih))
    split
    exacts [Mdeg _ _ (Submodule.subset_span ⟨w,rfl,rfl⟩), zero_mem _]

theorem square (n : ℕ) : B n true * B n true = 0 :=
  onWords fun w => by
    show B n true (B n true (word w)) = 0
    induction w with
    | nil => simp [Bnil]
    | cons a w ih =>
      obtain ⟨q,j⟩ := a
      rw [← M_word]
      cases q <;> simp [BM, sign, ih]

theorem cartan (w : List (Letter n)) :
    B n true (B n false (word w)) + B n false (B n true (word w)) =
      (w.length : ℂ) • word w := by
  induction w with
  | nil => simp [Bnil]
  | cons a w ih =>
    obtain ⟨q,j⟩ := a
    rw [← M_word, List.length_cons, Nat.cast_succ, add_smul, one_smul,
      ← map_smul, ← ih, map_add]
    cases q <;> simp [BM, sign] <;> module

theorem homogeneous (k : ℕ) : degree n k ≤
    LinearMap.eqLocus (B n true * B n false + B n false * B n true) ((k : ℂ) • 1) ⊓
      (degree n k).comap (B n false) :=
  Submodule.span_le.2 <| by
    rintro _ ⟨w,rfl,rfl⟩
    exact ⟨cartan w, Bdeg false w⟩

end
end PolynomialAction

open PolynomialAction in
theorem OMA.solution : type_of% @OMA.S_mo_96765_c2.main := by
  exact fun n => ⟨M, R, M_word, fun a b => by simp [R, P_word, diff], act, bracket, square n,
    fun k f hf =>
    have ⟨eq, mem⟩ := homogeneous k hf
    ⟨eq, fun hk closed => ⟨(k : ℂ)⁻¹ • B n false f, Submodule.smul_mem _ _ mem,
      by simp_all [hk.ne']⟩⟩⟩
