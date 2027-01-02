import OMAStatements.S_mo_499443_c2

open OMA.S_mo_499443_c2

namespace DistanceProof

variable {P Q : ℕ → Prop} {a : ℕ∞}

lemma upper {n : ℕ} (h : P n) : leastRadius P ≤ (n : ℕ∞) := by
  classical
  have e : ∃ m, P m := ⟨n, h⟩
  unfold leastRadius
  rw [dif_pos e]
  exact ENat.natCast_le_natCast.mpr (Nat.find_min' e h)

lemma attained (h : leastRadius P < ⊤) : ∃ n, P n ∧ leastRadius P = ↑n := by
  classical
  unfold leastRadius at *
  split at h
  · rename_i e
    exact ⟨_, Nat.find_spec e, dif_pos e⟩
  · exact absurd h (lt_irrefl _)

lemma lower (h : ∀ n, P n → a ≤ ↑n) : a ≤ leastRadius P := by
  rcases lt_or_eq_of_le (le_top : leastRadius P ≤ ⊤) with ht | ht
  · obtain ⟨n, hn, he⟩ := attained ht
    exact he.symm ▸ h n hn
  · rw [ht]; exact le_top

lemma sumBound (h : ∀ m n, P m → Q n → a ≤ ↑(m + n : ℕ)) :
    a ≤ leastRadius P + leastRadius Q := by
  by_cases hp : leastRadius P < ⊤
  · by_cases hq : leastRadius Q < ⊤
    · obtain ⟨m, hm, em⟩ := attained hp
      obtain ⟨n, hn, en⟩ := attained hq
      rw [em, en, ← Nat.cast_add]
      exact h m n hm hn
    · simp [not_lt.mp hq |>.antisymm le_top |>.symm]
  · simp [not_lt.mp hp |>.antisymm le_top |>.symm]

lemma zeroRadius : leastRadius P = 0 ↔ P 0 := by
  constructor
  · intro h
    obtain ⟨n, hn, he⟩ := attained (P := P) (by simp [h])
    have : n = 0 := by simpa using he.symm.trans h
    exact this ▸ hn
  · intro h
    exact le_antisymm (by simpa using upper h) zero_le

lemma addVanishing {S : Type} [CommSemiring S] {x y : S} {m n : ℕ}
    (hx : x ^ (m + 1) = 0) (hy : y ^ (n + 1) = 0) :
    (x + y) ^ (m + n + 1) = 0 :=
  (Commute.all x y).add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hx hy (by omega)

variable {R : Type} [CommRing R]

lemma rev (x y : R) : de x y ≤ de y x := by
  apply lower
  intro n hn
  apply upper
  rw [← neg_sub y x, neg_pow, hn, mul_zero]

lemma elem : metricLaws (de (R := R)) := by
  refine ⟨?_, fun x y => le_antisymm (rev x y) (rev y x), ?_⟩
  · intro x y
    simp [de, zeroRadius, sub_eq_zero]
  · intro x y z
    apply sumBound
    intro m n hx hy
    apply upper
    rw [← sub_add_sub_cancel x y z]
    exact addVanishing hx hy

lemma operations (x y u v : R) : de (x + u) (y + v) ≤ de x y + de u v ∧
    de (x * u) (y * v) ≤ de x y + de u v := by
  constructor
  · apply sumBound
    intro m n hx hu
    apply upper
    rw [show x + u - (y + v) = (x - y) + (u - v) by ring]
    exact addVanishing hx hu
  · apply sumBound
    intro m n hx hu
    apply upper
    rw [show x * u - y * v = (x - y) * u + y * (u - v) by ring]
    apply addVanishing (m := m) (n := n)
    · rw [mul_pow, hx, zero_mul]
    · rw [mul_pow, hu, mul_zero]

lemma revI (I J : Ideal R) : di I J ≤ di J I := by
  apply lower
  rintro n ⟨K, e, h⟩
  exact upper ⟨K, e.symm, h⟩

lemma ideals : metricLaws (di (R := R)) := by
  refine ⟨?_, fun I J => le_antisymm (revI I J) (revI J I), ?_⟩
  · intro I J
    rw [di, zeroRadius]
    simp
  · intro I J L
    apply sumBound
    rintro m n ⟨K, e, h⟩ ⟨T, f, g⟩
    apply upper
    refine ⟨K + T, ?_, addVanishing h g⟩
    rw [← add_assoc, e, add_right_comm J K T, f, add_right_comm L T K, add_assoc]

lemma matchElement (I J : Ideal R) (x : R) (hx : x ∈ I) :
    ∃ y ∈ J, de x y ≤ di I J := by
  rcases lt_or_eq_of_le (le_top : di I J ≤ ⊤) with ht | ht
  · obtain ⟨n, ⟨K, e, h⟩, he⟩ := attained ht
    have hx' : x ∈ J ⊔ K := by
      rw [← Ideal.add_eq_sup, ← e, Ideal.add_eq_sup]
      exact le_sup_left (a := I) (b := K) hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx'
    refine ⟨y, hy, ?_⟩
    rw [di, he]
    apply upper
    rw [add_sub_cancel_left]
    have hz' := Ideal.pow_mem_pow hz (n + 1)
    rw [h] at hz'
    exact hz'
  · exact ⟨0, J.zero_mem, ht.symm ▸ le_top⟩

lemma finiteE (x y : R) : de x y < ⊤ ↔ x - y ∈ nilradical R := by
  rw [mem_nilradical]
  constructor
  · intro h
    obtain ⟨n, hn, _⟩ := attained h
    exact ⟨_, hn⟩
  · rintro ⟨n, hn⟩
    apply lt_of_le_of_lt _ (WithTop.natCast_lt_top n)
    apply upper
    rw [pow_succ, hn, zero_mul]

lemma finiteI (I J : Ideal R) (ht : di I J < ⊤) :
    I + nilradical R = J + nilradical R := by
  obtain ⟨n, ⟨K, e, h⟩, _⟩ := attained ht
  have hk : K ≤ nilradical R := by
    intro x hx
    refine mem_nilradical.mpr ⟨n + 1, ?_⟩
    have t := Ideal.pow_mem_pow hx (n + 1)
    rw [h] at t
    exact t
  have eq : K + nilradical R = nilradical R := sup_eq_right.mpr hk
  calc
    _ = I + (K + nilradical R) := by rw [eq]
    _ = J + nilradical R := by rw [← add_assoc, e, add_assoc, eq]

end DistanceProof

open DistanceProof

theorem OMA.solution : type_of% @OMA.S_mo_499443_c2.main := by
  intro R inst
  refine ⟨elem, operations, ?_, ?_, ideals, ?_, matchElement, finiteE, ?_, finiteI, ?_⟩
  · exact fun ε h => ⟨ε, h, fun x y u v lt => lt_of_le_of_lt (operations x y u v).1 lt⟩
  · exact fun ε h => ⟨ε, h, fun x y u v lt => lt_of_le_of_lt (operations x y u v).2 lt⟩
  · intro I hi
    by_contra h
    have e := finiteI ⊤ I (lt_top_iff_ne_top.mpr h)
    obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal I hi
    rw [Ideal.add_eq_sup, Ideal.add_eq_sup, top_sup_eq] at e
    apply hm.ne_top
    exact top_unique (e.symm ▸ (sup_le hle (nilradical_le_prime M) : I ⊔ nilradical R ≤ M))
  · intro M _ _ _ x y h m
    have hm : (Module.annihilator R M).IsMaximal := IsSimpleModule.annihilator_isMaximal
    have ha := nilradical_le_prime (Module.annihilator R M) ((finiteE x y).mp h)
    exact sub_eq_zero.mp (by rw [← sub_smul]; exact Module.mem_annihilator.mp ha m)
  · constructor
    · intro H
      have ht := (H 0 (nilradical R)).mpr (by simp)
      obtain ⟨n, ⟨K, e, h⟩, _⟩ := attained ht
      rw [zero_add, Ideal.add_eq_sup] at e
      have hk : nilradical R ≤ K := sup_eq_right.mp e.symm
      refine ⟨n + 1, ?_⟩
      apply le_antisymm
      · exact (pow_le_pow_left' hk (n + 1)).trans h.le
      · exact bot_le
    · rintro ⟨n, hn⟩ I J
      refine ⟨finiteI I J, fun e => ?_⟩
      apply lt_of_le_of_lt _ (WithTop.natCast_lt_top n)
      apply upper
      exact ⟨nilradical R, e, by rw [pow_succ, hn, zero_mul]⟩
