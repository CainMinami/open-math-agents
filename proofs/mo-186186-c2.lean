import OMAStatements.S_mo_186186_c2

namespace OMA.S_mo_186186_c2
open TopologicalSpace
variable {X : Type} [TopologicalSpace X] {G Z : GS X} {I : Type}
  {U : I → Opens X} {q : MapG G Z} {A B : Family G}
  {c d e : OneC G U} {z w : Z.S ⊤} {f g : ZeroC G U}

lemma selfMem (A : Family G) (c : OneC G U) : c ∈ orbit A c := by
  refine ⟨fun _ => 1, fun _ => Subgroup.one_mem _, ?_⟩
  intro i j
  simp

lemma composeGauge (h : d ∈ orbit A c) (k : e ∈ orbit A d) : e ∈ orbit A c := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := k
  refine ⟨fun i => a i * b i, fun i => (A _).mul_mem (ha i) (hb i), ?_⟩
  intro i j
  rw [eb, ea, map_mul, map_mul]
  group

lemma orbitEq (h : d ∈ orbit A c) : orbit A d = orbit A c := by
  have rev : c ∈ orbit A d := by
    obtain ⟨a, ha, ea⟩ := h
    refine ⟨fun i => (a i)⁻¹, fun i => (A _).inv_mem (ha i), ?_⟩
    intro i j
    rw [ea, map_inv, map_inv]
    group
  exact Set.Subset.antisymm (fun _ k => composeGauge h k) (fun _ k => composeGauge rev k)

lemma changeCoeff (h : A ≤ B) (eq : orbit A c = orbit A d) :
    orbit B c = orbit B d := by
  have hc := selfMem A c
  rw [eq] at hc
  obtain ⟨a, ha, ea⟩ := hc
  exact orbitEq ⟨a, fun i => h _ (ha i), ea⟩

lemma neutral (A : Family G) (c : OneC G U) :
    orbit A c = orbit A 1 ↔ ∃ a : ZeroC G U, (∀ i, a i ∈ A _) ∧ diff a = c := by
  constructor
  · intro h
    have hc := selfMem A c
    rw [h] at hc
    obtain ⟨a, ha, ea⟩ := hc
    refine ⟨a, ha, ?_⟩
    funext i j
    simpa [diff] using (ea i j).symm
  · rintro ⟨a, ha, rfl⟩
    exact orbitEq ⟨a, ha, by intros; simp [diff]⟩

lemma isCoc (s : Subsheaf A) (h : Lifts q A z f) : Cocycle (kerOn q A) (diff f) := by
  constructor
  · intro i j
    refine ⟨(A _).mul_mem ((A _).inv_mem (s.res inf_le_left (h i).1))
      (s.res inf_le_right (h j).1), ?_⟩
    change q.p _ (diff f i j) = 1
    rw [diff, map_mul, map_inv, ← q.nat, ← q.nat,
      (h i).2, (h j).2, Z.comp, Z.comp, inv_mul_cancel]
  · intro i j k V hi hj hk
    simp only [diff, map_mul, map_inv, G.comp]
    group

lemma bound (h : Lifts q A z f) : boundary q A U z = orbit (kerOn q A) (diff f) := by
  ext d
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨fun i => (f i)⁻¹ * b i, ?_, ?_⟩
    · intro i
      refine ⟨(A _).mul_mem ((A _).inv_mem (h i).1) (hb i).1, ?_⟩
      change q.p _ ((f i)⁻¹ * b i) = 1
      rw [map_mul, map_inv, (h i).2, (hb i).2, inv_mul_cancel]
    · intro i j
      simp only [diff, map_mul, map_inv]
      group
  · rintro ⟨a, ha, ea⟩
    refine ⟨fun i => f i * a i, ?_, ?_⟩
    · intro i
      refine ⟨(A _).mul_mem (h i).1 (ha i).1, ?_⟩
      rw [map_mul, (h i).2, MonoidHom.mem_ker.mp (ha i).2, mul_one]
    · funext i j
      rw [ea]
      simp only [diff, map_mul]
      group

lemma sep (cov : iSup U = ⊤) (h : ∀ i, Z.res (le_top : U i ≤ ⊤) z = Z.res le_top w) :
    z = w := by
  apply (Z.glue U (fun _ => le_top) cov (fun i => Z.res le_top w) ?_).unique h (fun _ => rfl)
  intros
  rw [Z.comp, Z.comp]

lemma fibers (s : Subsheaf A) (cov : iSup U = ⊤) (_hf : Lifts q A z f) (hg : Lifts q A w g) :
    boundary q A U z = boundary q A U w ↔ z * w⁻¹ ∈ imageOf q A := by
  constructor
  · intro eq
    have h : diff g ∈ boundary q A U z := eq.symm ▸ (show diff g ∈ boundary q A U w from ⟨g,hg,rfl⟩)
    obtain ⟨b, hb, eb⟩ := h
    have compat : ∀ i j, G.res (inf_le_left : U i ⊓ U j ≤ U i) (b i * (g i)⁻¹) =
        G.res inf_le_right (b j * (g j)⁻¹) := by
      intro i j
      have he := congrFun (congrFun eb i) j
      simp only [diff] at he
      simp only [map_mul, map_inv]
      rw [inv_mul_eq_iff_eq_mul.mp he]
      group
    obtain ⟨a, ha, _⟩ := G.glue U (fun _ => le_top) cov _ compat
    refine ⟨a, s.local_mem U (fun _ => le_top) cov a ?_, sep cov ?_⟩
    · intro i
      rw [ha]
      exact (A _).mul_mem (hb i).1 ((A _).inv_mem (hg i).1)
    · intro i
      rw [q.nat, ha, map_mul, map_inv, (hb i).2, (hg i).2, map_mul, map_inv]
  · rintro ⟨a, ha, ea⟩
    have hb : Lifts q A z (fun i => G.res (le_top : U i ≤ ⊤) a * g i) := by
      intro i
      refine ⟨(A _).mul_mem (s.res le_top ha) (hg i).1, ?_⟩
      rw [map_mul, ← q.nat, ea, (hg i).2, map_mul, map_inv]
      group
    rw [bound hb, bound hg]
    congr 1
    funext i j
    simp only [diff, map_mul, G.comp]
    group

lemma descend (cov : iSup U = ⊤) (ha : ∀ i, f i ∈ A _)
    (hc : Cocycle (kerOn q A) (diff f)) : ∃ z, Lifts q A z f := by
  have compat : ∀ i j, Z.res (inf_le_left : U i ⊓ U j ≤ U i) (q.p _ (f i)) =
      Z.res inf_le_right (q.p _ (f j)) := by
    intro i j
    have he := MonoidHom.mem_ker.mp (hc.1 i j).2
    rw [diff, map_mul, map_inv, inv_mul_eq_one] at he
    rw [q.nat, q.nat, he]
  obtain ⟨z, hz, _⟩ := Z.glue U (fun _ => le_top) cov _ compat
  exact ⟨z, fun i => ⟨ha i, (hz i).symm⟩⟩

lemma globalLift (s : Subsheaf A) (h : z ∈ imageOf q A) :
    ∃ f : ZeroC G U, Lifts q A z f ∧ diff f = 1 := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨fun i => G.res le_top a, fun i => ⟨s.res le_top ha, (q.nat le_top a).symm⟩, ?_⟩
  funext i j
  simp [diff, G.comp]

lemma row (q : MapG G Z) (s : Subsheaf A) (cov : iSup U = ⊤) : ExactRow q A U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z f hf
    exact ⟨bound hf, diff f, isCoc s hf, (bound hf).symm⟩
  · intro z
    constructor
    · intro eq
      have h := selfMem (kerOn q A) (1 : OneC G U)
      rw [← eq] at h
      obtain ⟨b,hb,_⟩ := h
      obtain ⟨a,ha,ea⟩ := globalLift (U := U) s (q := q)
        (show (1 : Z.S ⊤) ∈ imageOf q A from ⟨1, (A _).one_mem, map_one _⟩)
      have e : boundary q A U z = boundary q A U 1 := by rw [eq, bound ha, ea]
      simpa using (fibers s cov hb ha).mp e
    · intro h
      obtain ⟨b,hb,eb⟩ := globalLift (U := U) s h
      rw [bound hb, eb]
  · ext t
    constructor
    · rintro ⟨z, ⟨a, ha⟩, rfl⟩
      exact ⟨diff a, isCoc s ha, (bound ha).symm,
        (neutral _ _).mpr ⟨a, fun i => (ha i).1, rfl⟩⟩
    · rintro ⟨c, hc, rfl, ec⟩
      obtain ⟨a, ha, rfl⟩ := (neutral _ _).mp ec
      obtain ⟨z,hz⟩ := descend cov ha hc
      exact ⟨z, ⟨a,hz⟩, bound hz⟩
  · rintro z ⟨a,ha⟩ w ⟨b,hb⟩
    exact fibers s cov ha hb

end OMA.S_mo_186186_c2

open OMA.S_mo_186186_c2
theorem OMA.solution : type_of% @OMA.S_mo_186186_c2.main := by
  intro X inst G Z q F s _epi I U cov prod
  let C := kerOn q F
  let K := kerOn q ⊤
  have inc : C ≤ K := fun _ _ h => ⟨Subgroup.mem_top _, h.2⟩
  have st : Subsheaf (⊤ : Family G) :=
    ⟨by intros; exact Subgroup.mem_top _, by intros; exact Subgroup.mem_top _⟩
  have big := row q st cov
  have nat : ∀ z (f : ZeroC G U), Lifts q F z f → boundary q ⊤ U z = orbit K (diff f) := by
    intro z f hf
    exact bound (f := f) (fun i => ⟨Subgroup.mem_top _, (hf i).2⟩)
  have loc : ∀ z ∈ imageOf q ⊤, ∃ f : ZeroC G U, Lifts q F z f := by
    rintro _ ⟨a, _, rfl⟩
    choose b hb k hk he using fun i => prod i (G.res le_top a)
    refine ⟨b, fun i => ⟨hb i, ?_⟩⟩
    rw [q.nat, he i, map_mul, MonoidHom.mem_ker.mp (hk i), mul_one]
  refine ⟨row q s cov, big, nat, ?_, ?_⟩
  · ext t
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨a, ha⟩ := loc z hz
      have ek := (big.2.1 z).mpr hz
      rw [nat z a ha] at ek
      exact ⟨⟨diff a, isCoc s ha, (bound ha).symm,
        (neutral _ _).mpr ⟨a, fun i => (ha i).1, rfl⟩⟩,
        ⟨diff a, isCoc s ha, (bound ha).symm, ek⟩⟩
    · rintro ⟨hf, ⟨c, _, ec, ek⟩⟩
      rw [← (row q s cov).2.2.1] at hf
      obtain ⟨z, ⟨a, ha⟩, ea⟩ := hf
      refine ⟨z, (big.2.1 z).mp ?_, ea⟩
      rw [nat z a ha]
      exact (changeCoeff inc ((bound ha).symm.trans (ea.trans ec.symm))).trans ek
  · intro z hz w hw
    obtain ⟨a, ha⟩ := loc z hz
    obtain ⟨b, hb⟩ := loc w hw
    exact fibers s cov ha hb
