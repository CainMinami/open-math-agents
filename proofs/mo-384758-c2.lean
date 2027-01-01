import OMAStatements.S_mo_384758_c2

open OMA.S_mo_384758_c2

namespace ChartProof

variable {R : Type} [CommRing R] {I J K : Ideal R} {a : R}

lemma extend (a f : R) (n m : ℕ) :
    frac a (a ^ m * f) (n + m) = frac a f n := by
  unfold frac
  rw [map_mul, map_pow, pow_add, mul_comm (_ ^ n), mul_mul_mul_comm, ← mul_pow,
    IsLocalization.Away.mul_invSelf, one_pow, one_mul]

lemma raiseOrder (ha : a ∈ I) {n : ℕ} {f : R} (hf : f ∈ I ^ n ⊓ J) (m : ℕ) :
    a ^ m * f ∈ I ^ (n + m) ⊓ J := by
  refine ⟨?_, J.mul_mem_left _ hf.2⟩
  rw [Nat.add_comm, pow_add]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ha m) hf.1

lemma common (ha : a ∈ I) {x y : Localization.Away a}
    (hx : x ∈ pieces I J a) (hy : y ∈ pieces I K a) (n : ℕ) :
    ∃ (m : ℕ) (u v : R), u ∈ I ^ (n + m) ⊓ J ∧ v ∈ I ^ (n + m) ⊓ K ∧
      frac a u (n + m) = x ∧ frac a v (n + m) = y := by
  obtain ⟨p, f, hf, rfl⟩ := hx
  obtain ⟨q, g, hg, rfl⟩ := hy
  refine ⟨p + q, a ^ (n + q) * f, a ^ (n + p) * g, ?_, ?_, ?_, ?_⟩
  · rw [show n + (p + q) = p + (n + q) by omega]
    exact raiseOrder ha hf _
  · rw [show n + (p + q) = q + (n + p) by omega]
    exact raiseOrder ha hg _
  · rw [show n + (p + q) = p + (n + q) by omega, extend]
  · rw [show n + (p + q) = q + (n + p) by omega, extend]

lemma addPieces (ha : a ∈ I) {x y : Localization.Away a}
    (hx : x ∈ pieces I J a) (hy : y ∈ pieces I J a) : x + y ∈ pieces I J a := by
  obtain ⟨m, u, v, hu, hv, rfl, rfl⟩ := common ha hx hy 0
  exact ⟨_, u + v, add_mem hu hv, by simp only [frac, map_add, add_mul]⟩

lemma mulPieces {x y : Localization.Away a}
    (hx : x ∈ pieces I ⊤ a) (hy : y ∈ pieces I J a) : x * y ∈ pieces I J a := by
  obtain ⟨p, f, hf, rfl⟩ := hx
  obtain ⟨q, g, hg, rfl⟩ := hy
  refine ⟨p + q, f * g, ⟨?_, J.mul_mem_left _ hg.2⟩, ?_⟩
  · rw [pow_add]
    exact Ideal.mul_mem_mul hf.1 hg.1
  · unfold frac
    rw [map_mul, pow_add, mul_mul_mul_comm]

lemma zeroPieces : (0 : Localization.Away a) ∈ pieces I J a :=
  ⟨0, 0, zero_mem _, by simp [frac]⟩

lemma chartMem (ha : a ∈ I) (x : blowupChart I a) : x.val ∈ pieces I ⊤ a := by
  refine Subring.closure_induction (s := pieces I ⊤ a)
    (p := fun z _ => z ∈ pieces I ⊤ a) (fun _ h => h) zeroPieces ?_
    (fun _ _ _ _ => addPieces ha) ?_ (fun _ _ _ _ => mulPieces) x.property
  · exact ⟨0, 1, by simp, by simp [frac]⟩
  · rintro _ _ ⟨n, f, hf, rfl⟩
    exact ⟨n, -f, neg_mem hf, by simp [frac]⟩

lemma strictMem (ha : a ∈ I) (x : blowupChart I a) :
    x ∈ strictTransform I J a ↔ x.val ∈ pieces I J a := by
  let L : Ideal (blowupChart I a) :=
    { carrier := {z | z.val ∈ pieces I J a}
      zero_mem' := zeroPieces
      add_mem' := fun hx hy => addPieces ha hx hy
      smul_mem' := fun r _ => mulPieces (chartMem ha r) }
  have h : strictTransform I J a ≤ L := Ideal.span_le.mpr (fun _ hz => hz)
  exact ⟨fun hx => h hx, fun hx => Ideal.subset_span hx⟩

lemma clear (a u v : R) (n : ℕ) (h : frac a u n = frac a v n) :
    ∃ k : ℕ, a ^ k * u = a ^ k * v := by
  have he := congrArg (fun x => (algebraMap R (Localization.Away a) a) ^ n * x) h
  simp only [frac, mul_left_comm (_ ^ n) (algebraMap R _ _), ← mul_pow,
    IsLocalization.Away.mul_invSelf, one_pow, mul_one] at he
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists
    (Submonoid.powers a) (Localization.Away a)).mp he
  exact ⟨k, hk⟩

lemma monoStrict (ha : a ∈ I) (h : J ≤ K) :
    strictTransform I J a ≤ strictTransform I K a := by
  intro x hx
  obtain ⟨n, f, hf, e⟩ := (strictMem ha x).mp hx
  exact (strictMem ha x).mpr ⟨n, f, ⟨hf.1, h hf.2⟩, e⟩

lemma chartFrac (_ha : a ∈ I) {n : ℕ} {f : R} (hf : f ∈ I ^ n) :
    frac a f n ∈ blowupChart I a :=
  Subring.subset_closure (s := pieces I ⊤ a) ⟨n, f, ⟨hf, trivial⟩, rfl⟩

end ChartProof

open ChartProof

theorem OMA.solution : type_of% @OMA.S_mo_384758_c2.main := by
  intro R _ I J K
  constructor
  · intro h a ha n f hf
    let x : blowupChart I a := ⟨frac a f n, chartFrac ha hf.1⟩
    have hx : x ∈ strictTransform I (J ⊔ K) a :=
      (strictMem ha x).mpr ⟨n, f, hf, rfl⟩
    rw [← h a ha] at hx
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.mp hx
    obtain ⟨m, u, v, hu, hv, eu, ev⟩ :=
      common ha ((strictMem ha y).mp hy) ((strictMem ha z).mp hz) n
    have eq : frac a (a ^ m * f) (n + m) = frac a (u + v) (n + m) := by
      rw [ChartProof.extend, show frac a (u + v) (n + m) =
        frac a u (n + m) + frac a v (n + m) by simp only [frac, map_add, add_mul], eu, ev]
      exact congrArg Subtype.val e.symm
    obtain ⟨k, hk⟩ := ChartProof.clear a _ _ _ eq
    refine ⟨m + k, ?_⟩
    rw [← Nat.add_assoc, Nat.add_comm m k, pow_add a k m, mul_assoc, hk, mul_add]
    exact Submodule.mem_sup.mpr ⟨_, raiseOrder ha hu k, _, raiseOrder ha hv k, rfl⟩
  · intro h a ha
    refine le_antisymm (sup_le (monoStrict ha le_sup_left) (monoStrict ha le_sup_right)) ?_
    intro x hx
    obtain ⟨n, f, hf, he⟩ := (strictMem ha x).mp hx
    obtain ⟨m, hm⟩ := h a ha n f hf
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.mp hm
    let y : blowupChart I a := ⟨frac a u (n + m), chartFrac ha hu.1⟩
    let z : blowupChart I a := ⟨frac a v (n + m), chartFrac ha hv.1⟩
    refine Submodule.mem_sup.mpr ⟨y, (strictMem ha y).mpr ⟨_, _, hu, rfl⟩,
      z, (strictMem ha z).mpr ⟨_, _, hv, rfl⟩, ?_⟩
    apply Subtype.ext
    change frac a u (n + m) + frac a v (n + m) = x.val
    rw [← he, ← ChartProof.extend a f n m, ← e]
    simp only [frac, map_add, add_mul]
