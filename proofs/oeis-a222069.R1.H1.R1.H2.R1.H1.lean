import OMAReductions.R_oeis_a222069_R1_H1_R1_H2_R1

-- Step oeis-a222069.R1.H1.R1.H2.R1.H1, hypothesis H1 of reduction oeis-a222069.R1.H1.R1.H2.R1
-- Credit: @flash631
-- Source: https://oeis.org/A222069
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/136619b9af26b034f6d4f23a232c834feca85e7d/reductions/oeis-a222069.R1.H1.R1.H2.R1.lean

/-!
# Nine nearby lattice points in five dimensions

Start at a nearest lattice point. Take absolute values and arrange
the five errors in decreasing order. If the two largest sum to
more than q, stepping towards the target in both coordinates gives
a closer lattice point.

In the remaining region we exhibit eight roots, in four disjoint
pairs, to go with the nearest lattice point. Translating back and
undoing the signed permutation preserves parity and distances.

The lower bound is sharp. With q = 2 and x = (1,0,0,0,0), the first
coordinate of a qualifying site is either zero or one, and the
other four squares sum to at most one. Parity leaves the origin
and the eight choices with first coordinate one and one other
nonzero coordinate equal to 1 or -1.
-/

namespace NineChamber

open Finset

/-- For ordered absolute errors a,...,e from a nearest lattice point,
the five alternatives select the pairs of coordinate steps. -/
lemma regions {q a b c d e : ℤ} (hp : 0 < q) (h0 : 0 ≤ e)
    (h1 : b ≤ a) (h2 : c ≤ b) (h3 : d ≤ c) (h4 : e ≤ d) (hq : a+b ≤ q) :
    let D := a^2+b^2+c^2+d^2+e^2
    let G (r : ℤ) := D ≤ 2*q*r
    G (a+e) ∧ (G (a-b) ∨ (G (a-c) ∧ G (b+d)) ∨ (G (a-d) ∧ G (b+e)) ∨
      (G (c+d) ∧ G (a-e)) ∨ (G (c+d) ∧ G (b+e))) := by
  intro D G
  have an : 0 ≤ a := by omega
  have bn : 0 ≤ b := by omega
  have cn : 0 ≤ c := by omega
  have dn : 0 ≤ d := by omega
  have aa := mul_le_mul_of_nonneg_right hq an
  have bb := mul_le_mul_of_nonneg_right hq bn
  have dd := mul_le_mul_of_nonneg_right hq dn
  have m := mul_le_mul_of_nonneg_left h1 bn
  have cb := pow_le_pow_left₀ cn h2 2
  have db := pow_le_pow_left₀ dn (h3.trans h2) 2
  have ed := pow_le_pow_left₀ h0 h4 2
  have eb : e^2 ≤ b*e := by rw [sq]; exact mul_le_mul_of_nonneg_right (by omega) h0
  have eq : e^2 ≤ q*e := by rw [sq]; exact mul_le_mul_of_nonneg_right (by omega) h0
  have cap : D ≤ q*(a+b)-2*b*(a-b)+e^2 := by
    unfold D
    linarith only [aa,bb,cb,db]
  have g : G (a+e) := by
    unfold G
    linarith only [cap,m,eq,mul_nonneg hp.le h0,mul_le_mul_of_nonneg_left h1 hp.le]
  refine ⟨g,?_⟩
  unfold G
  by_cases h : D ≤ 2*q*(c+d)
  · right; right; right
    by_cases p : D ≤ 2*q*(a-e)
    · exact Or.inl ⟨h,p⟩
    refine Or.inr ⟨h,?_⟩
    rcases le_total e (a-b) with l|l
    · linarith only [p,cap,eb,m,mul_le_mul_of_nonneg_left l bn]
    · linarith only [cap,m,eq,mul_le_mul_of_nonneg_left l hp.le]
  have big : 2*d < a := by
    by_contra! t
    have hc := mul_le_mul_of_nonneg_right (show 2*c ≤ q by omega) cn
    have hd := mul_le_mul_of_nonneg_right (show 2*d ≤ q by omega) dn
    have all : D ≤ 2*q*(c+d) := by
      unfold D
      linarith only [aa,m,hc,hd,ed,mul_le_mul_of_nonneg_left t hp.le,
        mul_le_mul_of_nonneg_left h3 hp.le,mul_nonneg hp.le cn]
    exact h all
  have ac : D ≤ q*(a+c) := by
    unfold D
    linarith only [aa,m,ed,mul_le_mul_of_nonneg_left h3 dn,
      mul_le_mul_of_nonneg_left (show c+2*d ≤ q by omega) cn]
  rcases le_total (a+d) (2*b) with z|z
  · refine Or.inr (Or.inr (Or.inl ⟨by linarith only [ac,h],?_⟩))
    unfold D
    linarith only [bb,cb,eq,mul_nonneg hp.le h0,mul_le_mul_of_nonneg_left z an,
      mul_le_mul_of_nonneg_left (show d ≤ a by omega) dn]
  have ad : D ≤ q*(a+d) := by
    unfold D
    linarith only [aa,dd,cb,ed,mul_le_mul_of_nonneg_left z bn,
      mul_le_mul_of_nonneg_left big.le dn]
  by_cases t : D ≤ 2*q*(a-b)
  · exact Or.inl t
  exact Or.inr (Or.inl ⟨by linarith only [ad,h],by linarith only [ad,t]⟩)

end NineChamber

namespace NineChamber

open Finset

lemma expand (f : Fin 5 → ℤ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  rw [show (univ : Finset (Fin 5)) = {0,1,2,3,4} by decide]
  simp

lemma vertex {q : ℤ} {y : Fin 5 → ℤ} {a b c d e : ℤ}
    (even : (2:ℤ) ∣ a+(b+(c+(d+e))))
    (small : (y 0-q*a)^2+((y 1-q*b)^2+((y 2-q*c)^2+((y 3-q*d)^2+(y 4-q*e)^2))) ≤ 2*q^2) :
    let z : Fin 5 → ℤ := ![a,b,c,d,e]
    (2:ℤ) ∣ ∑ i, z i ∧ ∑ i, (y i-q*z i)^2 ≤ 2*q^2 := by
  intro z
  constructor
  · rw [expand]
    exact even
  · rw [expand]
    exact small

/-- The arithmetic hypotheses on the nine sites are independent of
the finite checks on the four pairs. -/
lemma pack (P : (Fin 5 → ℤ) → Prop)
    (u0 v0 u1 v1 u2 v2 u3 v3 : Fin 5 → ℤ)
    (base : P ![0,0,0,0,0])
    (a0 : P u0) (b0 : P v0) (a1 : P u1) (b1 : P v1)
    (a2 : P u2) (b2 : P v2) (a3 : P u3) (b3 : P v3)
    (cert :
      let u := ![u0,u1,u2,u3]
      let v := ![v0,v1,v2,v3]
      let W : Finset (Fin 5 → ℤ) := {![0,0,0,0,0],u0,v0,u1,v1,u2,v2,u3,v3}
      9 ≤ W.card ∧ (∀ i j, u i = u j → i = j) ∧ (∀ i j, v i = v j → i = j) ∧
        (∀ i j, u i ≠ v j) ∧
        ∀ i, u i ∈ W ∧ v i ∈ W ∧ 4 ≤ ∑ j, (u i j - v i j)^2) :
    ∃ W : Finset (Fin 5 → ℤ), 9 ≤ W.card ∧ (∀ z ∈ W, P z) ∧
      ∃ u v : Fin 4 → Fin 5 → ℤ, Function.Injective u ∧ Function.Injective v ∧
        (∀ i j, u i ≠ v j) ∧
        ∀ i, u i ∈ W ∧ v i ∈ W ∧ 4 ≤ ∑ j, (u i j - v i j)^2 := by
  dsimp only at cert
  obtain ⟨n,hu,hv,hx,pairs⟩ := cert
  refine ⟨{![0,0,0,0,0],u0,v0,u1,v1,u2,v2,u3,v3},n,?_,![u0,u1,u2,u3],![v0,v1,v2,v3],
    fun i j => hu i j,fun i j => hv i j,hx,pairs⟩
  intro z hz
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

set_option maxHeartbeats 2600000 in
/-- Use the origin and eight roots of D₅. In each case pair them
so the two roots within any one pair are orthogonal. -/
lemma nineChamber : ∀ (q : ℤ), 0 < q → ∀ y : Fin 5 → ℤ,
    0 ≤ y 4 → Antitone y → y 0 + y 1 ≤ q →
    ∃ W : Finset (Fin 5 → ℤ), 9 ≤ W.card ∧
      (∀ z ∈ W, (2:ℤ) ∣ ∑ i, z i ∧ ∑ i, (y i - q * z i)^2 ≤ 2*q^2) ∧
      ∃ u v : Fin 4 → Fin 5 → ℤ, Function.Injective u ∧ Function.Injective v ∧
        (∀ i j, u i ≠ v j) ∧
        ∀ i, u i ∈ W ∧ v i ∈ W ∧ 4 ≤ ∑ j, (u i j - v i j)^2 := by
  intro q hp y h0 hy hq
  have h1 : y 1 ≤ y 0 := hy (by decide)
  have h2 : y 2 ≤ y 1 := hy (by decide)
  have h3 : y 3 ≤ y 2 := hy (by decide)
  have h4 : y 4 ≤ y 3 := hy (by decide)
  let P (z : Fin 5 → ℤ) := (2:ℤ) ∣ ∑ i, z i ∧ ∑ i, (y i - q*z i)^2 ≤ 2*q^2
  let D := (y 0)^2+(y 1)^2+(y 2)^2+(y 3)^2+(y 4)^2
  let G (r : ℤ) := D ≤ 2*q*r
  have mono {r s : ℤ} (h : G r) (le : r ≤ s) : G s :=
    h.trans (mul_le_mul_of_nonneg_left le (by positivity))
  obtain ⟨ap,alt⟩ := regions hp h0 h1 h2 h3 h4 hq
  have base : P ![0,0,0,0,0] := by
    have h : G q := mono ap (by omega)
    refine vertex (by decide) ?_
    dsimp [G,D] at h
    linarith only [h]
  have p12 : P ![1,1,0,0,0] := by
    have h : G (y 0 + y 1) := mono ap (by omega)
    refine vertex (by decide) ?_
    dsimp [G,D] at h
    linarith only [h]
  have p13 : P ![1,0,1,0,0] := by
    have h : G (y 0 + y 2) := mono ap (by omega)
    refine vertex (by decide) ?_
    dsimp [G,D] at h
    linarith only [h]
  have p14 : P ![1,0,0,1,0] := by
    have h : G (y 0 + y 3) := mono ap (by omega)
    refine vertex (by decide) ?_
    dsimp [G,D] at h
    linarith only [h]
  have p15 : P ![1,0,0,0,1] := by
    have h : G (y 0 + y 4) := mono ap (by omega)
    refine vertex (by decide) ?_
    dsimp [G,D] at h
    linarith only [h]
  have m12 (h : G (y 0 - y 1)) : P ![1,-1,0,0,0] := by
    refine vertex (by decide) ?_
    dsimp [G,D] at h
    linarith only [h]
  have m13 (h : G (y 0 - y 2)) : P ![1,0,-1,0,0] := by
    refine vertex (by decide) ?_
    dsimp [G,D] at h
    linarith only [h]
  have m14 (h : G (y 0 - y 3)) : P ![1,0,0,-1,0] := by
    refine vertex (by decide) ?_
    dsimp [G,D] at h
    linarith only [h]
  have m15 (h : G (y 0 - y 4)) : P ![1,0,0,0,-1] := by
    refine vertex (by decide) ?_
    dsimp [G,D] at h
    linarith only [h]
  have p23 (h : G (y 1 + y 2)) : P ![0,1,1,0,0] := by
    refine vertex (by decide) ?_
    dsimp [G,D] at h
    linarith only [h]
  have p24 (h : G (y 1 + y 3)) : P ![0,1,0,1,0] := by
    refine vertex (by decide) ?_
    dsimp [G,D] at h
    linarith only [h]
  have p25 (h : G (y 1 + y 4)) : P ![0,1,0,0,1] := by
    refine vertex (by decide) ?_
    dsimp [G,D] at h
    linarith only [h]
  have p34 (h : G (y 2 + y 3)) : P ![0,0,1,1,0] := by
    refine vertex (by decide) ?_
    dsimp [G,D] at h
    linarith only [h]
  rcases alt with amB|⟨amC,bpD⟩|⟨amD,bpE⟩|⟨cpD,amE⟩|⟨cpD,bpE⟩
  · refine pack P _ _ _ _ _ _ _ _ base
      p12 (m12 amB) p13 (m13 (mono amB (by omega)))
      p14 (m14 (mono amB (by omega))) p15 (m15 (mono amB (by omega))) ?_
    decide
  · refine pack P _ _ _ _ _ _ _ _ base
      p13 (m13 amC) p14 (m14 (mono amC (by omega)))
      p15 (p23 (mono bpD (by omega))) (m15 (mono amC (by omega))) (p24 bpD) ?_
    decide
  · refine pack P _ _ _ _ _ _ _ _ base
      p13 (p24 (mono bpE (by omega))) p14 (m14 amD)
      p15 (p23 (mono bpE (by omega))) (m15 (mono amD (by omega))) (p25 bpE) ?_
    decide
  · refine pack P _ _ _ _ _ _ _ _ base
      p12 (p34 cpD) p13 (p24 (mono cpD (by omega)))
      p14 (p23 (mono cpD (by omega))) p15 (m15 amE) ?_
    decide
  · refine pack P _ _ _ _ _ _ _ _ base
      p12 (p34 cpD) p13 (p24 (mono cpD (by omega)))
      p14 (p25 bpE) p15 (p23 (mono cpD (by omega))) ?_
    decide

end NineChamber

namespace NineOrbit

open Finset

private lemma nearest (q : ℤ) (x : Fin 5 → ℤ) :
    ∃ b : Fin 5 → ℤ, (2 : ℤ) ∣ ∑ i, b i ∧
      ∀ z : Fin 5 → ℤ, (2 : ℤ) ∣ ∑ i, z i →
        ∑ i, (x i - q * b i)^2 ≤ ∑ i, (x i - q * z i)^2 := by
  let P := fun t : ℤ => ∃ z : Fin 5 → ℤ, (2 : ℤ) ∣ ∑ i, z i ∧
    ∑ i, (x i - q * z i)^2 = t
  have lower : ∃ a : ℤ, ∀ t, P t → a ≤ t := by
    refine ⟨0, ?_⟩
    rintro t ⟨z, _, rfl⟩
    exact sum_nonneg fun i _ => sq_nonneg _
  have inhabited : ∃ t, P t := ⟨_, 0, by simp, rfl⟩
  obtain ⟨t, ⟨b, hb, rfl⟩, hmin⟩ := Int.exists_least_of_bdd lower inhabited
  exact ⟨b, hb, fun z hz => hmin _ ⟨z, hz, rfl⟩⟩

/-- Undo the sign choices and permutation, then translate back to the nearest point. -/
private lemma transport (q : ℤ) (x b : Fin 5 → ℤ) (hb : (2 : ℤ) ∣ ∑ i, b i)
    (σ : Equiv.Perm (Fin 5)) :
    ∃ F : (Fin 5 → ℤ) → (Fin 5 → ℤ), Function.Injective F ∧ F 0 = b ∧
      (∀ z, (2 : ℤ) ∣ ∑ i, z i → (2 : ℤ) ∣ ∑ i, F z i) ∧
      (∀ z, ∑ i, (x i - q * F z i)^2 =
        ∑ i, (|x (σ i) - q * b (σ i)| - q * z i)^2) ∧
      ∀ z w, ∑ i, (F z i - F w i)^2 = ∑ i, (z i - w i)^2 := by
  let S := fun (z : Fin 5 → ℤ) (i : Fin 5) =>
    if 0 ≤ x i - q * b i then z (σ.symm i) else -z (σ.symm i)
  let F := fun (z : Fin 5 → ℤ) (i : Fin 5) => b i + S z i
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · intro z w h
    funext i
    have e := congrFun h (σ i)
    simp only [F, S, Equiv.symm_apply_apply, add_right_inj] at e
    split at e <;> simpa using e
  · funext i
    simp [F, S]
  · intro z hz
    have hd : (2 : ℤ) ∣ ∑ i, (S z i - z (σ.symm i)) := by
      apply dvd_sum
      intro i _
      dsimp [S]
      split
      · simp
      · exact ⟨-z (σ.symm i), by ring⟩
    rw [sum_sub_distrib, σ.symm.sum_comp z] at hd
    have hs := dvd_add hd hz
    rw [sub_add_cancel] at hs
    dsimp [F]
    rw [sum_add_distrib]
    exact dvd_add hb hs
  · intro z
    apply Fintype.sum_equiv σ.symm
    intro i
    by_cases hi : 0 ≤ x i - q * b i
    · simp only [F, S, Equiv.apply_symm_apply, if_pos hi, abs_of_nonneg hi]
      ring
    · simp only [F, S, Equiv.apply_symm_apply, if_neg hi, abs_of_neg (lt_of_not_ge hi)]
      ring
  · intro z w
    apply Fintype.sum_equiv σ.symm
    intro i
    dsimp [F, S]
    split <;> ring

lemma liftNine (sorted : ∀ (q : ℤ), 0 < q → ∀ y : Fin 5 → ℤ,
    0 ≤ y 4 → Antitone y → y 0 + y 1 ≤ q →
    ∃ W : Finset (Fin 5 → ℤ), 9 ≤ W.card ∧
      (∀ z ∈ W, (2:ℤ) ∣ ∑ i, z i ∧ ∑ i, (y i - q * z i)^2 ≤ 2*q^2) ∧
      ∃ u v : Fin 4 → Fin 5 → ℤ, Function.Injective u ∧ Function.Injective v ∧
        (∀ i j, u i ≠ v j) ∧
        ∀ i, u i ∈ W ∧ v i ∈ W ∧ 4 ≤ ∑ j, (u i j - v i j)^2) :
  ∀ (q : ℕ), 0 < q → ∀ x : Fin 5 → ℤ,
    ∃ W : Finset (Fin 5 → ℤ), 9 ≤ W.card ∧
      (∀ z ∈ W, (2:ℤ) ∣ ∑ i, z i ∧ ∑ i, (x i - (q:ℤ) * z i)^2 ≤ 2*(q:ℤ)^2) ∧
      ∃ u v : Fin 4 → Fin 5 → ℤ, Function.Injective u ∧ Function.Injective v ∧
        (∀ i j, u i ≠ v j) ∧
        ∀ i, u i ∈ W ∧ v i ∈ W ∧ 4 ≤ ∑ j, (u i j - v i j)^2 := by
  intro q hq x
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  obtain ⟨b, hb, hmin⟩ := nearest q x
  let f := fun i => -|x i - (q : ℤ) * b i|
  let σ := Tuple.sort f
  let y := fun i => |x (σ i) - (q : ℤ) * b (σ i)|
  have hy : Antitone y := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort f hij)
  obtain ⟨F, hinj, hzero, heven, hdist, hpair⟩ := transport q x b hb σ
  change ∀ z, ∑ i, (x i - (q : ℤ) * F z i)^2 = ∑ i, (y i - q * z i)^2 at hdist
  have hbound : y 0 + y 1 ≤ q := by
    let v : Fin 5 → ℤ := ![1, 1, 0, 0, 0]
    have hv : (2 : ℤ) ∣ ∑ i, v i := by norm_num [v, Fin.sum_univ_succ]
    have h := hmin (F v) (heven v hv)
    rw [← hzero, hdist, hdist] at h
    simp [v, Fin.sum_univ_succ] at h
    apply le_of_mul_le_mul_left _ hq'
    linarith only [h]
  obtain ⟨W, hw, hW, u, v, hu, hv, huv, hp⟩ := sorted q hq' y (abs_nonneg _) hy hbound
  refine ⟨W.image F, ?_, ?_, F ∘ u, F ∘ v, hinj.comp hu, hinj.comp hv, ?_, ?_⟩
  · rw [card_image_of_injective _ hinj]
    exact hw
  · intro w hw'
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw'
    obtain ⟨he, hd⟩ := hW z hz
    exact ⟨heven z he, (hdist z).trans_le hd⟩
  · exact fun i j h => huv i j (hinj h)
  · intro i
    obtain ⟨hui, hvi, hsep⟩ := hp i
    refine ⟨mem_image_of_mem F hui, mem_image_of_mem F hvi, ?_⟩
    simp only [Function.comp_apply, hpair]
    exact hsep

end NineOrbit

theorem OMA.solution : OMA.R_oeis_a222069_R1_H1_R1_H2_R1.H1 := by
  exact NineOrbit.liftNine NineChamber.nineChamber
