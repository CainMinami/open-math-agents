import OMAStatements.S_mo_40472_c2

open OMA.S_mo_40472_c2
namespace NecklaceProof
variable {K : Type} [Field K] {n : ℕ}

private theorem factor {V W : Type} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (p : V →ₗ[K] W) (l : V →ₗ[K] K)
    (h : LinearMap.ker p ≤ LinearMap.ker l) :
    ∃ g : W →ₗ[K] K, ∀ x, l x = g (p x) := by
  obtain ⟨s, hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  obtain ⟨g, hg⟩ := (l.comp s).exists_extend
  refine ⟨g, fun x => ?_⟩
  have he : g (p x) = l (s (p.rangeRestrict x)) :=
    DFunLike.congr_fun hg (p.rangeRestrict x)
  rw [he, ← sub_eq_zero, ← map_sub]
  apply h
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (p.rangeRestrict x)).symm

private theorem cyclic (L : OMA.S_mo_40472_c2.Poly K →ₗ[K] K) :
    commSpace K ≤ LinearMap.ker L ↔
    ∀ u v : Word, L (mon K (u ++ v)) = L (mon K (v ++ u)) := by
  rw [commSpace, Submodule.span_le]
  constructor
  · intro h u v
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact h ⟨u, v, rfl⟩
  · rintro h _ ⟨u, v, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, h u v, sub_self]

private theorem identify (k : Type) [Field k] : E k = LinearMap.ker (balance k) := by
  let q : OMA.S_mo_40472_c2.Poly k →ₗ[k] (Necklace →₀ k) :=
    Finsupp.linearCombination k (fun w => Finsupp.single (neck w) (1 : k))
  have eq : q.comp (bracket k) = balance k := by
    apply Finsupp.lhom_ext
    intro w c
    simp [bracket, balance, mon, q, Finsupp.linearCombination_single]
  have ker : LinearMap.ker q = commSpace k := by
    apply le_antisymm
    · intro p hp
      by_contra hn
      obtain ⟨L, hL, hl⟩ := Submodule.exists_le_ker_of_notMem hn
      let f : Necklace → k := Quot.lift (fun w => L (mon k w)) (by
        rintro _ _ ⟨u,v,rfl,rfl⟩
        exact (cyclic L).mp hl u v)
      have hf : L = (Finsupp.linearCombination k f).comp q := by
        apply Finsupp.lhom_ext
        intro w c
        simp [q, Finsupp.linearCombination_single]
        change L (Finsupp.single w c) = c • L (Finsupp.single w 1)
        rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
      apply hL
      rw [hf, LinearMap.comp_apply, LinearMap.mem_ker.mp hp, map_zero]
    · rw [commSpace, Submodule.span_le]
      rintro _ ⟨u,v,rfl⟩
      have e : neck (u ++ v) = neck (v ++ u) := Quot.sound ⟨u,v,rfl,rfl⟩
      simp [LinearMap.mem_ker, q, mon, Finsupp.linearCombination_single, e]
  rw [E, ← ker, ← eq]
  rfl

private theorem traceZero (A B : Mat K n) (p : OMA.S_mo_40472_c2.Poly K) (hp : p ∈ E K) :
    Matrix.trace ((A * B - B * A) * evaluate A B p) = 0 := by
  let L := (Matrix.traceLinearMap (Fin n) K K).comp (evaluate A B)
  have h : commSpace K ≤ LinearMap.ker L := by
    apply (cyclic L).mpr
    intro u v
    simp [L, evaluate, mon, Finsupp.linearCombination_single, wordVal, List.prod_append]
    exact Matrix.trace_mul_comm _ _
  have eq : (evaluate A B).comp (bracket K) =
      (LinearMap.mulLeft K (A * B - B * A)).comp (evaluate A B) := by
    apply Finsupp.lhom_ext
    intro w c
    simp [evaluate, bracket, mon, Finsupp.linearCombination_single, wordVal,
      sub_mul, mul_assoc]
  have hz : Matrix.trace (evaluate A B (bracket K p)) = 0 := h hp
  change Matrix.trace (((evaluate A B).comp (bracket K)) p) = 0 at hz
  rw [eq] at hz
  exact hz
end NecklaceProof

open NecklaceProof
theorem OMA.solution : type_of% @OMA.S_mo_40472_c2.main := by
  intro k inst
  refine ⟨identify k, ?_⟩
  intro d A B
  let T := (Matrix.traceLinearMap (Fin d) k k).comp (LinearMap.mulLeft k (A * B - B * A))
  constructor
  · rintro h L ⟨f,hf⟩
    have eq : L.comp (evaluate A B) = (Finsupp.linearCombination k f).comp (balance k) := by
      apply Finsupp.lhom_ext
      intro w c
      simp [evaluate, balance, Finsupp.linearCombination_single, hf]
    have hk : LinearMap.ker T ≤ LinearMap.ker L := by
      intro M hM
      obtain ⟨p,hp,he⟩ := (h M.transpose).mpr (by
        rw [Matrix.transpose_transpose, Matrix.trace_mul_comm]
        exact hM)
      have em : evaluate A B p = M := Matrix.transpose_injective he
      rw [identify] at hp
      rw [LinearMap.mem_ker, ← em]
      change (L.comp (evaluate A B)) p = 0
      rw [eq, LinearMap.comp_apply, LinearMap.mem_ker.mp hp, map_zero]
    obtain ⟨g,hg⟩ := factor T L hk
    refine ⟨g 1, fun M => ?_⟩
    change L M = g 1 * T M
    rw [hg, mul_comm]
    simpa using (map_smul g (T M) (1 : k))
  · intro h N
    constructor
    · rintro ⟨p,hp,rfl⟩
      rw [Matrix.transpose_transpose, Matrix.trace_mul_comm]
      exact traceZero A B p hp
    · intro hz
      suffices N.transpose ∈ (E k).map (evaluate A B) by
        obtain ⟨p,hp,he⟩ := this
        exact ⟨p,hp, by rw [he, Matrix.transpose_transpose]⟩
      by_contra hn
      obtain ⟨L,hL,hl⟩ := Submodule.exists_le_ker_of_notMem hn
      have hk : LinearMap.ker (balance k) ≤ LinearMap.ker (L.comp (evaluate A B)) := by
        rw [← identify]
        intro p hp
        exact hl (show evaluate A B p ∈ (E k).map (evaluate A B) from ⟨p,hp,rfl⟩)
      obtain ⟨g,hg⟩ := factor (balance k) (L.comp (evaluate A B)) hk
      obtain ⟨c,hc⟩ := h L ⟨fun a => g (Finsupp.single a (1 : k)), fun w => by
        simpa [evaluate, balance, mon, Finsupp.linearCombination_single] using hg (mon k w)⟩
      apply hL
      rw [hc, Matrix.trace_mul_comm, hz, mul_zero]
