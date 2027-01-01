import OMAStatements.S_mo_51982_c2

open OMA.S_mo_51982_c2 KaehlerDifferential
namespace ConeProof
variable {k A G M : Type} [Field k] [CommRing A] [IsLocalRing A] [Algebra k A]
  [CommRing G] [Algebra k G] [AddCommGroup M] [Module G M] [Module k M]
  [IsScalarTower k G M] {R : GrRing k A G} (C : Comparison R M)

private lemma atZero (w : Ω[A⁄k]) : w ∈ F k A 0 := by
  simp [F]

private lemma evaluate {n : ℕ} {w : Ω[A⁄k]} {x : Ω[G⁄k]} (h : Forms R n w x) :
    w ∈ F k A n ∧ C.delta.liftKaehlerDifferential x = C.sym n w := by
  induction h with
  | zero =>
    refine ⟨zero_mem _, ?_⟩
    rw [map_zero]
    exact ((C.ker _ _ (zero_mem (F k A n))).mpr (zero_mem (F k A (n+1)))).symm
  | term a b ha hb =>
    refine ⟨Submodule.smul_mem_smul ha (Submodule.mem_top : D k A b ∈ ⊤), ?_⟩
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, C.degOne b hb]
    exact (C.act n 0 a _ ha (atZero _)).symm
  | add _ _ ih jh =>
    exact ⟨add_mem ih.1 jh.1, by rw [map_add, ih.2, jh.2, C.add _ _ _ ih.1 jh.1]⟩

private lemma inSpan {n : ℕ} {w : Ω[A⁄k]} {x : Ω[G⁄k]} (h : Forms R n w x) :
    w ∈ Submodule.span A (D k A '' (m A : Set A)) := by
  induction h with
  | zero => exact zero_mem _
  | term a b _ hb => exact Submodule.smul_mem _ a (Submodule.subset_span ⟨b, hb, rfl⟩)
  | add _ _ ih jh => exact add_mem ih jh

private lemma decompose (h0 : ∀ a, D k G (R.sym 0 a) = 0) (x : Ω[G⁄k]) :
    ∃ s : Finset ℕ, ∀ t : Finset ℕ, s ⊆ t →
      ∃ y : ℕ → Ω[G⁄k], (∀ n, ∃ w, Forms R n w (y n)) ∧ ∑ n ∈ t, y n = x := by
  let P := fun z : Ω[G⁄k] => ∃ s : Finset ℕ, ∀ t : Finset ℕ, s ⊆ t →
      ∃ y : ℕ → Ω[G⁄k], (∀ n, ∃ w, Forms R n w (y n)) ∧ ∑ n ∈ t, y n = z
  have pz : P 0 := ⟨∅, fun t _ => ⟨fun _ => 0, fun _ => ⟨0, .zero⟩, by simp⟩⟩
  have pa : ∀ u v, P u → P v → P (u+v) := by
    rintro u v ⟨s, hs⟩ ⟨r, hr⟩
    refine ⟨s ∪ r, fun t ht => ?_⟩
    obtain ⟨a, ha, ea⟩ := hs t (Finset.subset_union_left.trans ht)
    obtain ⟨b, hb, eb⟩ := hr t (Finset.subset_union_right.trans ht)
    refine ⟨fun n => a n + b n, fun n => ?_, by rw [Finset.sum_add_distrib, ea, eb]⟩
    obtain ⟨_, h⟩ := ha n
    obtain ⟨_, g⟩ := hb n
    exact ⟨_, .add h g⟩
  have pd : ∀ b : G, ∀ c : G, P (c • D k G b) := by
    refine R.generated (fun b => ∀ c : G, P (c • D k G b)) ?_ ?_ ?_ ?_
    · intro a c
      rw [h0, smul_zero]
      exact pz
    · intro b hb
      refine R.generate (fun c => P (c • D k G (R.sym 1 b))) ?_ ?_ ?_
      · rw [zero_smul]; exact pz
      · intro u v hu hv
        rw [add_smul]; exact pa _ _ hu hv
      · intro i a ha
        refine ⟨{i}, fun t ht => ⟨fun n => if n = i then
          R.sym i a • D k G (R.sym 1 b) else 0, ?_, ?_⟩⟩
        · intro n
          by_cases e : n = i
          · subst n
            simp only
            exact ⟨_, .term a b ha hb⟩
          · simp only [if_neg e]; exact ⟨0, .zero⟩
        · simp [show i ∈ t from ht (by simp)]
    · intro u v hu hv c
      rw [map_add, smul_add]; exact pa _ _ (hu c) (hv c)
    · intro u v hu hv c
      rw [Derivation.leibniz, smul_add, smul_smul, smul_smul]
      exact pa _ _ (hv _) (hu _)
  have hx : x ∈ Submodule.span G (Set.range (D k G)) := by
    rw [span_range_derivation]; trivial
  suffices ∀ c : G, P (c • x) by simpa using this 1
  refine Submodule.span_induction (p := fun z _ => ∀ c : G, P (c • z)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨b, rfl⟩; exact pd b
  · intro c; rw [smul_zero]; exact pz
  · intro u v _ _ hu hv c; rw [smul_add]; exact pa _ _ (hu c) (hv c)
  · intro a u _ hu c; rw [smul_smul]; exact hu _

private lemma component {t : Finset ℕ} {y : ℕ → Ω[G⁄k]}
    (hy : ∀ n, ∃ w, Forms R n w (y n)) {i : ℕ} (hi : i ∈ t) :
    C.proj i (C.delta.liftKaehlerDifferential (∑ n ∈ t, y n)) =
      C.delta.liftKaehlerDifferential (y i) := by
  rw [map_sum, map_sum, Finset.sum_eq_single_of_mem i hi]
  · obtain ⟨w, hw⟩ := hy i
    obtain ⟨hm, he⟩ := evaluate C hw
    rw [he, C.extract i i w hm, if_pos rfl]
  · intro j _ hj
    obtain ⟨w, hw⟩ := hy j
    obtain ⟨hm, he⟩ := evaluate C hw
    rw [he, C.extract i j w hm, if_neg (Ne.symm hj)]

private lemma sameSymbol (w v : Ω[A⁄k]) :
    C.sym 0 w = C.sym 0 v ↔ w - v ∈ F k A 1 := by
  refine Iff.trans ?_ (C.ker 0 (w-v) (atZero _))
  have e := C.add 0 _ _ (atZero (w-v)) (atZero v)
  rw [sub_add_cancel] at e
  rw [e, add_eq_right]

private lemma onto (h : ∀ w : Ω[A⁄k],
    ∃ v ∈ Submodule.span A (D k A '' (m A : Set A)), w - v ∈ F k A 1) :
    Function.Surjective C.delta.liftKaehlerDifferential := by
  let L := LinearMap.range C.delta.liftKaehlerDifferential
  have plus (n : ℕ) (u v : Ω[A⁄k]) (hu : u ∈ F k A n) (hv : v ∈ F k A n)
      (a : C.sym n u ∈ L) (b : C.sym n v ∈ L) : C.sym n (u+v) ∈ L := by
    rw [C.add n u v hu hv]
    exact L.add_mem a b
  have base (w : Ω[A⁄k]) : C.sym 0 w ∈ L := by
    obtain ⟨v, hv, e⟩ := h w
    rw [(sameSymbol C w v).mpr e]
    refine Submodule.span_induction (p := fun z _ => C.sym 0 z ∈ L) ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨D k G (R.sym 1 b), by rw [Derivation.liftKaehlerDifferential_comp_D, C.degOne b hb]⟩
    · rw [(C.ker 0 0 (atZero _)).mpr (zero_mem (F k A 1))]
      exact L.zero_mem
    · intro a b _ _; exact plus 0 a b (atZero _) (atZero _)
    · intro a z _ hz
      have ha : a ∈ m A ^ 0 := by simp
      rw [show C.sym 0 (a • z) = _ from C.act 0 0 a z ha (atZero _)]
      exact L.smul_mem _ hz
  change ∀ y, y ∈ L
  refine C.generate (fun y => y ∈ L) L.zero_mem (fun _ _ => L.add_mem) ?_
  intro n w hw
  refine Submodule.smul_induction_on' (p := fun z _ => C.sym n z ∈ L)
    (show w ∈ (m A ^ n : Ideal A) • (⊤ : Submodule A (Ω[A⁄k])) from hw) ?_ ?_
  · intro a ha z _
    rw [show C.sym n (a • z) = _ from C.act n 0 a z ha (atZero _)]
    exact L.smul_mem _ (base z)
  · intro a ha b hb; exact plus n a b ha hb

end ConeProof

open ConeProof

theorem OMA.solution : type_of% @OMA.S_mo_51982_c2.main := by
  intro k A G M _ _ _ _ _ _ _ _ _ _ R C
  constructor
  · rintro ⟨hi, hs⟩
    have h0 : ∀ a, D k G (R.sym 0 a) = 0 := by
      intro a
      apply hi
      rw [Derivation.liftKaehlerDifferential_comp_D, C.degZero, map_zero]
    refine ⟨h0, ?_, ?_⟩
    · intro w
      obtain ⟨x, hx⟩ := hs (C.sym 0 w)
      obtain ⟨s, h⟩ := decompose h0 x
      obtain ⟨y, hy, e⟩ := h (insert 0 s) (Finset.subset_insert _ _)
      have p := component C hy (Finset.mem_insert_self 0 s)
      obtain ⟨v, hv⟩ := hy 0
      rw [e, hx, C.extract 0 0 w (atZero _), if_pos rfl, (evaluate C hv).2] at p
      exact ⟨v, inSpan hv, (sameSymbol C w v).mp p⟩
    · intro n w x h hw
      obtain ⟨hm, he⟩ := evaluate C h
      apply hi
      rw [he, (C.ker n w hm).mpr hw, map_zero]
  · rintro ⟨h0, hg, hr⟩
    refine ⟨?_, onto C hg⟩
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    obtain ⟨s, h⟩ := decompose h0 x
    obtain ⟨y, hy, e⟩ := h s (by exact le_rfl)
    rw [Submodule.mem_bot, ← e]
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨w, hw⟩ := hy i
    obtain ⟨hm, he⟩ := evaluate C hw
    have p := component C hy hi
    rw [e, hx, map_zero, he] at p
    exact hr i w _ hw ((C.ker i w hm).mp p.symm)
