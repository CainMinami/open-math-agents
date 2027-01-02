import OMAReductions.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1_H2_R1

-- Credit: @djinyus
-- Credit: @Antamansid for the finite automaton implementation in the parent
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4debefee443c7414728ea45ef99d90c3cf55d1cb/reductions/PudlakFiniteDomain.np_inter_conp_no_complete_language.R1.H2.R1.lean
/-
Replace a separator working on the entire promise by one test distinguishing
a single ultrafilter of pairs. Neither its orientation nor global correctness
is prescribed. In the absence of a separator every finite family of tests
has a collision. A cofinal ultrafilter turns these finite collisions into
simultaneous agreement for every test, including all finite automata.
-/

namespace OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1_H2_R1_H2_R1

open ComplexityTheory Filter
open OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1_H2_R1 (finite_both finiteBuffer)

/-- Closure under a binary choice made by a test from both classes. -/
def H1 : Prop :=
  ∀ C P Q : DecisionProblem, C ∈ NP ∩ coNP → P ∈ NP → Q ∈ NP →
    (fun x => if C x then P x else Q x) ∈ NP

/-- The distinguishing test can depend on the given ultrafilter. -/
def H2 : Prop :=
  ∀ A B : DecisionProblem, A ∈ coNP → B ∈ coNP → (∀ x, ¬ (A x ∧ B x)) →
    {x | A x = false ∧ B x = false}.Infinite →
    ∀ U : Ultrafilter (List Bool × List Bool),
    (∀ᶠ z in (U : Filter (List Bool × List Bool)), A z.1 ∧ B z.2) →
    (∀ N : ℕ, ∀ᶠ z in (U : Filter (List Bool × List Bool)), N ≤ z.1.length ∧ N ≤ z.2.length) →
    (∀ (Q : Type) [Fintype Q] (go : Q → Bool → Q),
      ∀ᶠ z in (U : Filter (List Bool × List Bool)), ∀ q : Q, z.1.foldl go q = z.2.foldl go q) →
    ∃ S : DecisionProblem, S ∈ NP ∩ coNP ∧
      ∀ᶠ z in (U : Filter (List Bool × List Bool)), S z.1 ≠ S z.2

theorem paste (h : H1) {C P Q : DecisionProblem}
    (hc : C ∈ NP ∩ coNP) (hp : P ∈ NP ∩ coNP) (hq : Q ∈ NP ∩ coNP) :
    (fun x => if C x then P x else Q x) ∈ NP ∩ coNP := by
  refine ⟨h C P Q hc hp.1 hq.1,?_⟩
  change (fun x => !(if C x then P x else Q x)) ∈ NP
  convert h C Pᶜ Qᶜ hc hp.2 hq.2 using 1
  funext x
  cases C x <;> simp only [Bool.false_eq_true,if_false,if_true] <;> rfl

private theorem constant_test (b : Bool) : (fun _ : List Bool => b) ∈ NP ∩ coNP :=
  finite_both () (fun _ _ => ()) (fun _ => b)

private theorem separate_finite (h : H1) (F : Finset {L : DecisionProblem // L ∈ NP ∩ coNP})
    (A B : List Bool → Prop)
    (diff : ∀ x y, A x → B y → (∀ L ∈ F, L.val x = L.val y) → False) :
    ∃ S : DecisionProblem, S ∈ NP ∩ coNP ∧
      (∀ x, A x → S x = true) ∧ (∀ x, B x → S x = false) := by
  classical
  induction F using Finset.induction_on generalizing A B with
  | empty =>
    by_cases ex : ∃ x, A x
    · obtain ⟨x,hx⟩ := ex
      exact ⟨_,constant_test true,fun _ _ => rfl,
        fun y hy => (diff x y hx hy (by simp)).elim⟩
    · exact ⟨_,constant_test false,fun x hx => (ex ⟨x,hx⟩).elim,fun _ _ => rfl⟩
  | @insert L F _ ih =>
    have part (b : Bool) := ih (fun x => A x ∧ L.val x = b) (fun y => B y ∧ L.val y = b)
      (by
        intro x y hx hy agree
        apply diff x y hx.1 hy.1
        intro K hk
        rcases Finset.mem_insert.mp hk with rfl|hm
        · exact hx.2.trans hy.2.symm
        · exact agree K hm)
    obtain ⟨P,hp,pa,pb⟩ := part true
    obtain ⟨Q,hq,qa,qb⟩ := part false
    refine ⟨_,paste h L.property hp hq,?_,?_⟩
    · intro x hx
      cases e : L.val x
      · exact qa x ⟨hx,e⟩
      · exact pa x ⟨hx,e⟩
    · intro x hx
      cases e : L.val x
      · exact qb x ⟨hx,e⟩
      · exact pb x ⟨hx,e⟩

private theorem automata {U : Ultrafilter (List Bool × List Bool)}
    (agree : ∀ L : DecisionProblem, L ∈ NP ∩ coNP →
      ∀ᶠ z in (U : Filter (List Bool × List Bool)), L z.1 = L z.2)
    (Q : Type) [Fintype Q] (go : Q → Bool → Q) :
    ∀ᶠ z in (U : Filter (List Bool × List Bool)), ∀ q : Q, z.1.foldl go q = z.2.foldl go q := by
  classical
  apply eventually_all.mpr
  intro q
  have hits : ∀ᶠ z in (U : Filter (List Bool × List Bool)), ∀ a : Q,
      decide (z.1.foldl go q = a) = decide (z.2.foldl go q = a) :=
    eventually_all.mpr (fun a => agree _ (finite_both q go (fun b => decide (b = a))))
  filter_upwards [hits] with z hz
  simpa using hz (z.2.foldl go q)

private theorem long_pairs {U : Ultrafilter (List Bool × List Bool)}
    (apart : ∀ᶠ z in (U : Filter (List Bool × List Bool)), z.1 ≠ z.2)
    (same : ∀ (Q : Type) [Fintype Q] (go : Q → Bool → Q),
      ∀ᶠ z in (U : Filter (List Bool × List Bool)), ∀ q : Q, z.1.foldl go q = z.2.foldl go q)
    (N : ℕ) : ∀ᶠ z in (U : Filter (List Bool × List Bool)), N ≤ z.1.length ∧ N ≤ z.2.length := by
  classical
  let X := {x : List Bool // x.length < N}
  let _ : Finite X := finiteBuffer N
  let _ : Fintype X := Fintype.ofFinite X
  let buf (x : List Bool) : Option X := if h : x.length < N then some ⟨x,h⟩ else none
  let step (s : Option X) (b : Bool) := s.bind (fun x => buf (x.val ++ [b]))
  have run (x : List Bool) : x.foldl step (buf []) = buf x := by
    induction x using List.reverseRecOn with
    | nil => rfl
    | append_singleton x b ih =>
      rw [List.foldl_append,ih]
      by_cases h : x.length < N
      · simp [step,buf,h]
      · simp [step,buf,h]
        omega
  filter_upwards [apart,same (Option X) step] with z ne hz
  have e := hz (buf [])
  rw [run,run] at e
  by_cases hx : z.1.length < N
  · by_cases hy : z.2.length < N
    · simp [buf,hx,hy] at e
      exact (ne (congrArg Subtype.val e)).elim
    · simp [buf,hx,hy] at e
  · by_cases hy : z.2.length < N
    · simp [buf,hx,hy] at e
    · omega

theorem main : H1 → H2 → OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1_H2_R1.H2 := by
  classical
  intro h local_test A B ha hb disj gap _
  by_contra fail
  let I := {L : DecisionProblem // L ∈ NP ∩ coNP}
  have meet (F : Finset I) : ∃ z : List Bool × List Bool, A z.1 ∧ B z.2 ∧
      ∀ L ∈ F, L.val z.1 = L.val z.2 := by
    by_contra none
    apply fail
    exact separate_finite h F (fun x => A x) (fun x => B x)
      (fun x y hx hy eq => none ⟨(x,y),hx,hy,eq⟩)
  choose f hf using meet
  let V := Ultrafilter.of (atTop : Filter (Finset I))
  let U := Ultrafilter.map f V
  have side : ∀ᶠ z in (U : Filter (List Bool × List Bool)), A z.1 ∧ B z.2 := by
    unfold U
    rw [Ultrafilter.coe_map,eventually_map]
    exact Eventually.of_forall (fun F => ⟨(hf F).1,(hf F).2.1⟩)
  have agree (L : DecisionProblem) (hl : L ∈ NP ∩ coNP) :
      ∀ᶠ z in (U : Filter (List Bool × List Bool)), L z.1 = L z.2 := by
    unfold U
    rw [Ultrafilter.coe_map,eventually_map]
    apply Eventually.filter_mono (Ultrafilter.of_le (atTop : Filter (Finset I)))
    let i : I := ⟨L,hl⟩
    filter_upwards [eventually_ge_atTop ({i} : Finset I)] with F hF
    exact (hf F).2.2 i (hF (Finset.mem_singleton_self _))
  have apart : ∀ᶠ z in (U : Filter (List Bool × List Bool)), z.1 ≠ z.2 := by
    filter_upwards [side] with z hz
    exact fun e => disj z.2 ⟨e ▸ hz.1,hz.2⟩
  have same := automata (U := U) agree
  obtain ⟨S,hs,ne⟩ := local_test A B ha hb disj gap U side (long_pairs apart same) same
  obtain ⟨_,eq,neq⟩ := ((agree S hs).and ne).exists
  exact neq eq

end OMA.R_PudlakFiniteDomain_np_inter_conp_no_complete_language_R1_H2_R1_H2_R1
