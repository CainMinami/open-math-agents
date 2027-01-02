import OMAStatements.S_arxiv_1803_09558_c2
import Mathlib

namespace P1803
open OMA.S_arxiv_1803_09558_c2 MvPolynomial

variable {k : Type} [Field k]

/-- Everything is spanned by 1, y0, y1, y0 y1 over a subalgebra containing x0, x1 and suitable monic quadratics. -/
lemma dec (A : Subalgebra k (Coord k)) (h0 : x0 k ∈ A) (h1 : x1 k ∈ A) (p q : Coord k)
    (hp : p ∈ A) (hq : q ∈ A) (h2 : y0 k ^ 2 + p * y0 k ∈ A) (h3 : y1 k ^ 2 + q * y1 k ∈ A)
    (f : Coord k) : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ e ∈ A,
      f = a + b * y0 k + c * y1 k + e * (y0 k * y1 k) := by
  induction f using MvPolynomial.induction_on with
  | C r => exact ⟨C r, A.algebraMap_mem r, 0, A.zero_mem, 0, A.zero_mem, 0, A.zero_mem, by ring⟩
  | add f g hf hg =>
    obtain ⟨a, ha, b, hb, c, hc, e, he, rfl⟩ := hf
    obtain ⟨a', ha', b', hb', c', hc', e', he', rfl⟩ := hg
    exact ⟨a + a', A.add_mem ha ha', b + b', A.add_mem hb hb', c + c', A.add_mem hc hc', e + e',
      A.add_mem he he', by ring⟩
  | mul_X f i hf =>
    obtain ⟨a, ha, b, hb, c, hc, e, he, rfl⟩ := hf
    have key : ∀ z ∈ A, ∃ a' ∈ A, ∃ b' ∈ A, ∃ c' ∈ A, ∃ e' ∈ A,
        (a + b * y0 k + c * y1 k + e * (y0 k * y1 k)) * z =
        a' + b' * y0 k + c' * y1 k + e' * (y0 k * y1 k) := fun z hz =>
      ⟨a * z, A.mul_mem ha hz, b * z, A.mul_mem hb hz, c * z, A.mul_mem hc hz, e * z,
        A.mul_mem he hz, by ring⟩
    fin_cases i
    · exact key _ h0
    · exact key _ h1
    · refine ⟨b * (y0 k ^ 2 + p * y0 k), A.mul_mem hb h2, a - b * p,
        A.sub_mem ha (A.mul_mem hb hp), e * (y0 k ^ 2 + p * y0 k), A.mul_mem he h2, c - e * p,
        A.sub_mem hc (A.mul_mem he hp), ?_⟩
      change _ * y0 k = _
      ring
    · refine ⟨c * (y1 k ^ 2 + q * y1 k), A.mul_mem hc h3, e * (y1 k ^ 2 + q * y1 k),
        A.mul_mem he h3, a - c * q, A.sub_mem ha (A.mul_mem hc hq), b - e * q,
        A.sub_mem hb (A.mul_mem he hq), ?_⟩
      change _ * y1 k = _
      ring

lemma x0ne : x0 k ≠ 0 := X_ne_zero _
lemma x1ne : x1 k ≠ 0 := X_ne_zero _

lemma cop {b c : Coord k} (h : b * x0 k = c * x1 k) : ∃ b', b = x1 k * b' := by
  have hd : x1 k ∣ b * x0 k := ⟨c, by rw [h]; ring⟩
  have hp : Prime (x1 k) := by
    have := (MvPolynomial.X_prime (R := k) (i := (1 : Fin 4)))
    exact this
  rcases hp.dvd_or_dvd hd with h | h
  · exact h
  · exfalso
    have h' : (X 1 : Coord k) ∣ X 0 := h
    rw [MvPolynomial.X_dvd_X] at h'
    simp at h'

/-- The common argument for both groups. -/
lemma core (A : Subalgebra k (Coord k)) (d0 d1 Δ : Coord k → Coord k)
    (p0 p1 t : Coord k) (hp0 : p0 ≠ 0) (hp1 : p1 ≠ 0) (htA : t ∈ A) (hx0 : x0 k ∈ A) (hx1 : x1 k ∈ A)
    (hdec : ∀ f : Coord k, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ e ∈ A,
      f = a + b * y0 k + c * y1 k + e * (y0 k * y1 k))
    (h0 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A,
      d0 (a + b * y0 k + c * y1 k + e * (y0 k * y1 k)) = (b + e * y1 k) * p0)
    (h1 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A,
      d1 (a + b * y0 k + c * y1 k + e * (y0 k * y1 k)) = (c + e * y0 k) * p1)
    (h0m : ∀ f, d0 (x1 k * f) = x1 k * d0 f) (h1m : ∀ f, d1 (x1 k * f) = x1 k * d1 f)
    (hΔ : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A,
      Δ (a + b * y0 k + c * y1 k + e * (y0 k * y1 k)) =
        b * x0 k + c * x1 k + e * (x0 k * y1 k + x1 k * y0 k + t))
    (h2 : (2 : Coord k) = 0) (f : Coord k) (hf : Δ f = 0) :
    ∃ a ∈ A, ∃ b ∈ A, f = a + b * u k := by
  have z : ∀ x : Coord k, x + x = 0 := fun x => by rw [← two_mul, h2, zero_mul]
  have n : ∀ x : Coord k, -x = x := fun x => neg_eq_of_add_eq_zero_left (z x)
  have d0A : ∀ a ∈ A, d0 a = 0 := fun a ha => by
    simpa using h0 a ha 0 A.zero_mem 0 A.zero_mem 0 A.zero_mem
  have d1A : ∀ a ∈ A, d1 a = 0 := fun a ha => by
    simpa using h1 a ha 0 A.zero_mem 0 A.zero_mem 0 A.zero_mem
  have ker : ∀ g, d0 g = 0 → d1 g = 0 → g ∈ A := by
    intro g g0 g1
    obtain ⟨a, ha, b, hb, c, hc, e, he, rfl⟩ := hdec g
    rw [h0 a ha b hb c hc e he] at g0
    rw [h1 a ha b hb c hc e he] at g1
    have g0 := (mul_eq_zero.1 g0).resolve_right hp0
    have g1 := (mul_eq_zero.1 g1).resolve_right hp1
    have q := h1 b hb 0 A.zero_mem e he 0 A.zero_mem
    have q' : b + 0 * y0 k + e * y1 k + 0 * (y0 k * y1 k) = 0 := by linear_combination g0
    have q0 := d1A 0 A.zero_mem
    rw [q', q0] at q
    have he0 : e = 0 := by
      have := (mul_eq_zero.1 q.symm).resolve_right hp1
      simpa using this
    subst he0
    have hb0 : b = 0 := by simpa using g0
    have hc0 : c = 0 := by simpa using g1
    subst hb0; subst hc0
    simpa using ha
  obtain ⟨a, ha, b, hb, c, hc, e, he, rfl⟩ := hdec f
  rw [hΔ a ha b hb c hc e he] at hf
  have he0 : e = 0 := by
    have q := h0 (b * x0 k + c * x1 k + e * t)
      (A.add_mem (A.add_mem (A.mul_mem hb hx0) (A.mul_mem hc hx1)) (A.mul_mem he htA))
      (e * x1 k) (A.mul_mem he hx1) (e * x0 k) (A.mul_mem he hx0) 0 A.zero_mem
    have q' : (b * x0 k + c * x1 k + e * t) + (e * x1 k) * y0 k + (e * x0 k) * y1 k +
        0 * (y0 k * y1 k) = 0 := by linear_combination hf
    rw [q', d0A 0 A.zero_mem] at q
    have := (mul_eq_zero.1 q.symm).resolve_right hp0
    have : e * x1 k = 0 := by simpa using this
    exact (mul_eq_zero.1 this).resolve_right x1ne
  subst he0
  have hbc : b * x0 k = c * x1 k := by
    have : b * x0 k = -(c * x1 k) := eq_neg_of_add_eq_zero_left (by simpa using hf)
    rw [this, n]
  obtain ⟨b', rfl⟩ := cop hbc
  have hc' : c = x0 k * b' := by
    apply mul_right_cancel₀ (x1ne (k := k)); rw [← hbc]; ring
  subst hc'
  refine ⟨a, ha, b', ker b' ?_ ?_, by unfold u; ring⟩
  · have := d0A _ hb
    rw [h0m] at this
    exact (mul_eq_zero.1 this).resolve_left x1ne
  · have := d1A _ hb
    rw [h1m] at this
    exact (mul_eq_zero.1 this).resolve_left x1ne

lemma uniq (A : Subalgebra k (Coord k)) (d0 : Coord k → Coord k) (p0 : Coord k) (hp0 : p0 ≠ 0)
    (hx0 : x0 k ∈ A) (hx1 : x1 k ∈ A)
    (h0 : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ e ∈ A,
      d0 (a + b * y0 k + c * y1 k + e * (y0 k * y1 k)) = (b + e * y1 k) * p0)
    (f : Coord k) (hf : ∃ a ∈ A, ∃ b ∈ A, f = a + b * u k) :
    ∃! ab : Coord k × Coord k, ab.1 ∈ A ∧ ab.2 ∈ A ∧ f = ab.1 + ab.2 * u k := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hf
  refine ⟨(a, b), ⟨ha, hb, rfl⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨ha', hb', h⟩
  simp only at ha' hb' h
  have e1 := h0 a ha (b * x1 k) (A.mul_mem hb hx1) (b * x0 k) (A.mul_mem hb hx0) 0 A.zero_mem
  have e2 := h0 a' ha' (b' * x1 k) (A.mul_mem hb' hx1) (b' * x0 k) (A.mul_mem hb' hx0) 0 A.zero_mem
  have q1 : a + b * x1 k * y0 k + b * x0 k * y1 k + 0 * (y0 k * y1 k) = a + b * u k := by
    unfold u; ring
  have q2 : a' + b' * x1 k * y0 k + b' * x0 k * y1 k + 0 * (y0 k * y1 k) = a' + b' * u k := by
    unfold u; ring
  rw [q1, h] at e1
  rw [q2, e1] at e2
  have e3 := mul_right_cancel₀ hp0 e2
  simp only [zero_mul, add_zero] at e3
  have e4 := mul_right_cancel₀ x1ne e3
  subst e4
  have e5 := add_right_cancel h
  rw [e5]

lemma two0 [CharP k 2] : (2 : Coord k) = 0 := by
  have := CharP.cast_eq_zero (Coord k) 2
  exact_mod_cast this

lemma deriv_zero (E : Derivation k (Coord k) (Coord k)) (s : Set (Coord k))
    (hs : ∀ x ∈ s, E x = 0) : ∀ a ∈ Algebra.adjoin k s, E a = 0 := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r => exact E.map_algebraMap r
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy]; simp

lemma hom_fix (E : Coord k →ₐ[k] Coord k) (s : Set (Coord k))
    (hs : ∀ x ∈ s, E x = x) : ∀ a ∈ Algebra.adjoin k s, E a = a := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap r => exact E.commutes r
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

/-- partial derivatives -/
noncomputable def E (k : Type) [Field k] (v : Fin 4 → Coord k) : Derivation k (Coord k) (Coord k) :=
  mkDerivation k v

lemma Ex (v : Fin 4 → Coord k) : E k v (x0 k) = v 0 ∧ E k v (x1 k) = v 1 ∧ E k v (y0 k) = v 2 ∧
    E k v (y1 k) = v 3 :=
  ⟨mkDerivation_X _ _ _, mkDerivation_X _ _ _, mkDerivation_X _ _ _, mkDerivation_X _ _ _⟩

lemma EA [CharP k 2] (v : Fin 4 → Coord k) (h0 : v 0 = 0) (h1 : v 1 = 0) :
    ∀ a ∈ baseG k, E k v a = 0 := by
  obtain ⟨a, b, c, d⟩ := Ex v
  refine deriv_zero _ _ ?_
  have h2 := two0 (k := k)
  rintro x (rfl | rfl | rfl | rfl)
  · rw [a, h0]
  · rw [b, h1]
  · rw [pow_two, Derivation.leibniz, c]; simp only [smul_eq_mul]
    linear_combination (y0 k * v 2) * h2
  · rw [pow_two, Derivation.leibniz, d]; simp only [smul_eq_mul]
    linear_combination (y1 k * v 3) * h2

lemma Eval [CharP k 2] (v : Fin 4 → Coord k) (h0 : v 0 = 0) (h1 : v 1 = 0) :
    ∀ a ∈ baseG k, ∀ b ∈ baseG k, ∀ c ∈ baseG k, ∀ e ∈ baseG k,
      E k v (a + b * y0 k + c * y1 k + e * (y0 k * y1 k)) =
        b * v 2 + c * v 3 + e * (v 2 * y1 k + v 3 * y0 k) := by
  intro a ha b hb c hc e he
  obtain ⟨-, -, q, r⟩ := Ex v
  have := EA v h0 h1
  simp only [map_add, Derivation.leibniz, q, r, this a ha, this b hb, this c hc, this e he,
    smul_eq_mul]
  ring

/-- substitutions -/
noncomputable def S (k : Type) [Field k] (p q : Coord k) : Coord k →ₐ[k] Coord k :=
  aeval ![x0 k, x1 k, y0 k + p, y1 k + q]

lemma Sx (p q : Coord k) : S k p q (x0 k) = x0 k ∧ S k p q (x1 k) = x1 k ∧
    S k p q (y0 k) = y0 k + p ∧ S k p q (y1 k) = y1 k + q := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · first
    | exact (aeval_X _ _).trans rfl

lemma SA [CharP k 2] (p q : Coord k) (hp : p = 0 ∨ p = x0 k) (hq : q = 0 ∨ q = x1 k) :
    ∀ a ∈ baseH k, S k p q a = a := by
  obtain ⟨a, b, c, d⟩ := Sx p q
  refine hom_fix _ _ ?_
  have h2 := two0 (k := k)
  rintro x (rfl | rfl | rfl | rfl)
  · exact a
  · exact b
  · unfold n0
    simp only [map_add, map_mul, map_pow, a, c]
    rcases hp with rfl | rfl
    · ring
    · linear_combination (x0 k * y0 k + x0 k ^ 2) * h2
  · unfold n1
    simp only [map_add, map_mul, map_pow, b, d]
    rcases hq with rfl | rfl
    · ring
    · linear_combination (x1 k * y1 k + x1 k ^ 2) * h2

lemma Sval [CharP k 2] (p q : Coord k) (hp : p = 0 ∨ p = x0 k) (hq : q = 0 ∨ q = x1 k) :
    ∀ a ∈ baseH k, ∀ b ∈ baseH k, ∀ c ∈ baseH k, ∀ e ∈ baseH k,
      S k p q (a + b * y0 k + c * y1 k + e * (y0 k * y1 k)) -
        (a + b * y0 k + c * y1 k + e * (y0 k * y1 k)) =
        b * p + c * q + e * (p * y1 k + q * y0 k + p * q) := by
  intro a ha b hb c hc e he
  obtain ⟨-, -, r, s⟩ := Sx p q
  have := SA p q hp hq
  simp only [map_add, map_mul, r, s, this a ha, this b hb, this c hc, this e he]
  ring

lemma mG : x0 k ∈ baseG k ∧ x1 k ∈ baseG k ∧ y0 k ^ 2 ∈ baseG k ∧ y1 k ^ 2 ∈ baseG k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Algebra.subset_adjoin (by simp)

lemma mH : x0 k ∈ baseH k ∧ x1 k ∈ baseH k ∧ n0 k ∈ baseH k ∧ n1 k ∈ baseH k := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Algebra.subset_adjoin (by simp)

lemma hG0 [CharP k 2] : ∀ a ∈ baseG k, ∀ b ∈ baseG k, ∀ c ∈ baseG k, ∀ e ∈ baseG k,
      E k ![0, 0, 1, 0] (a + b * y0 k + c * y1 k + e * (y0 k * y1 k)) = (b + e * y1 k) * 1 := by
  intro a ha b hb c hc e he
  rw [Eval _ rfl rfl a ha b hb c hc e he]
  simp

lemma hH0 [CharP k 2] : ∀ a ∈ baseH k, ∀ b ∈ baseH k, ∀ c ∈ baseH k, ∀ e ∈ baseH k,
      (fun f => S k (x0 k) 0 f - f) (a + b * y0 k + c * y1 k + e * (y0 k * y1 k)) =
        (b + e * y1 k) * x0 k := by
  intro a ha b hb c hc e he
  refine (Sval _ _ (Or.inr rfl) (Or.inl rfl) a ha b hb c hc e he).trans ?_
  ring

lemma invG [CharP k 2] (f : Coord k) (hf : D k f = 0) :
    ∃ a ∈ baseG k, ∃ b ∈ baseG k, f = a + b * u k := by
  obtain ⟨m0, m1, m2, m3⟩ := mG (k := k)
  refine core (baseG k) (E k ![0, 0, 1, 0]) (E k ![0, 0, 0, 1]) (D k) 1 1 0 one_ne_zero one_ne_zero
    (Subalgebra.zero_mem _) m0 m1 ?_ hG0 ?_ ?_ ?_ ?_ two0 f hf
  · exact dec _ m0 m1 0 0 (Subalgebra.zero_mem _) (Subalgebra.zero_mem _) (by simpa using m2)
      (by simpa using m3)
  · intro a ha b hb c hc e he
    rw [Eval _ rfl rfl a ha b hb c hc e he]
    simp
  · intro f
    rw [Derivation.leibniz, (Ex _).2.1]; simp
  · intro f
    rw [Derivation.leibniz, (Ex _).2.1]; simp
  · intro a ha b hb c hc e he
    refine (Eval ![0, 0, x0 k, x1 k] rfl rfl a ha b hb c hc e he).trans ?_
    simp

lemma invH [CharP k 2] (f : Coord k) (hf : σ k f = f) :
    ∃ a ∈ baseH k, ∃ b ∈ baseH k, f = a + b * u k := by
  obtain ⟨m0, m1, m2, m3⟩ := mH (k := k)
  refine core (baseH k) (fun f => S k (x0 k) 0 f - f) (fun f => S k 0 (x1 k) f - f)
    (fun f => S k (x0 k) (x1 k) f - f) (x0 k) (x1 k) (x0 k * x1 k) x0ne x1ne
    (Subalgebra.mul_mem _ m0 m1) m0 m1 ?_ hH0 ?_ ?_ ?_ ?_ two0 f (sub_eq_zero.2 hf)
  · exact dec _ m0 m1 (x0 k) (x1 k) m0 m1 m2 m3
  · intro a ha b hb c hc e he
    rw [Sval _ _ (Or.inl rfl) (Or.inr rfl) a ha b hb c hc e he]
    ring
  · intro f
    simp only [map_mul, (Sx _ _).2.1]; ring
  · intro f
    simp only [map_mul, (Sx _ _).2.1]; ring
  · intro a ha b hb c hc e he
    exact Sval _ _ (Or.inr rfl) (Or.inr rfl) a ha b hb c hc e he

section count
variable [CharP k 2]

lemma z2 (x : k) : x + x = 0 := CharTwo.add_self_eq_zero x

lemma sqbij [Finite k] : Function.Bijective (fun x : k => x ^ 2) := by
  refine Finite.injective_iff_bijective.1 fun x y h => ?_
  change x ^ 2 = y ^ 2 at h
  have : (x + y) ^ 2 = 0 := by rw [CharTwo.add_sq, h]; exact z2 _
  have := pow_eq_zero_iff (two_ne_zero) |>.1 this
  have h3 : x = -y := eq_neg_of_add_eq_zero_left this
  rw [h3, CharTwo.neg_eq]

lemma cardpow : Nat.card (Fin 4 → k) = Nat.card k ^ 4 := by
  rw [Nat.card_fun]; simp

lemma count1 [Finite k] :
    Nat.card {v : Fin 5 → k // v 4 ^ 2 = v 0 ^ 2 * v 3 + v 2 ^ 2 * v 1} = Nat.card k ^ 4 := by
  rw [← cardpow]
  refine Nat.card_congr (Equiv.ofBijective (fun v i => v.1 (Fin.castSucc i)) ⟨?_, ?_⟩)
  · rintro ⟨v, hv⟩ ⟨w, hw⟩ h
    have e : ∀ i : Fin 4, v i.castSucc = w i.castSucc := fun i => congrFun h i
    have e0 : v 0 = w 0 := e 0
    have e1 : v 1 = w 1 := e 1
    have e2 : v 2 = w 2 := e 2
    have e3 : v 3 = w 3 := e 3
    have e4 : v 4 = w 4 := sqbij.1 (by simp only; rw [hv, hw, e0, e1, e2, e3])
    ext i; fin_cases i <;> assumption
  · intro w
    obtain ⟨z, hz⟩ := sqbij.2 (w 0 ^ 2 * w 3 + w 2 ^ 2 * w 1)
    refine ⟨⟨![w 0, w 1, w 2, w 3, z], hz⟩, ?_⟩
    funext i; fin_cases i <;> rfl

open Classical in
lemma count2 :
    Nat.card {v : Fin 5 → k // v 4 ^ 2 + v 0 * v 2 * v 4 = v 0 ^ 2 * v 3 + v 2 ^ 2 * v 1} =
      Nat.card k ^ 4 := by
  rw [← cardpow]
  let φ : {v : Fin 5 → k // v 4 ^ 2 + v 0 * v 2 * v 4 = v 0 ^ 2 * v 3 + v 2 ^ 2 * v 1} →
      (Fin 4 → k) := fun v =>
    if v.1 0 ≠ 0 then ![v.1 0, v.1 2, v.1 1, v.1 4] else
    if v.1 2 ≠ 0 then ![v.1 0, v.1 2, v.1 3, v.1 4] else ![v.1 0, v.1 2, v.1 1, v.1 3]
  have f0 : ∀ v, φ v 0 = v.1 0 := by intro v; simp only [φ]; split_ifs <;> rfl
  have f1 : ∀ v, φ v 1 = v.1 2 := by intro v; simp only [φ]; split_ifs <;> rfl
  refine Nat.card_congr (Equiv.ofBijective φ ⟨?_, ?_⟩)
  · intro v w h
    have e0 : v.1 0 = w.1 0 := by rw [← f0, ← f0, h]
    have e2 : v.1 2 = w.1 2 := by rw [← f1, ← f1, h]
    have a2 := congrFun h 2
    have a3 := congrFun h 3
    obtain ⟨v, hv⟩ := v
    obtain ⟨w, hw⟩ := w
    simp only at e0 e2
    simp only [φ] at a2 a3
    rw [e0, e2] at a2 a3
    rw [e0, e2] at hv
    have fin : v 1 = w 1 → v 3 = w 3 → v 4 = w 4 →
        (⟨v, by rw [e0, e2]; exact hv⟩ : {v : Fin 5 → k //
          v 4 ^ 2 + v 0 * v 2 * v 4 = v 0 ^ 2 * v 3 + v 2 ^ 2 * v 1}) = ⟨w, hw⟩ := by
      intro b1 b3 b4
      ext i; fin_cases i <;> assumption
    by_cases h0 : w 0 = 0
    · by_cases h2 : w 2 = 0
      · simp [h0, h2] at a2 a3 hv hw
        exact fin a2 a3 (by rw [hv, hw])
      · simp [h0, h2] at a2 a3
        refine fin ?_ a2 a3
        rw [a3, a2, ← sub_eq_zero] at hv
        rw [← sub_eq_zero] at hw
        have : w 2 ^ 2 * (v 1 - w 1) = 0 := by linear_combination hw - hv
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 h2))
    · simp [h0] at a2 a3
      refine fin a2 ?_ a3
      rw [a3, a2] at hv
      have : w 0 ^ 2 * (v 3 - w 3) = 0 := by linear_combination hw - hv
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 h0))
  · intro w
    by_cases h0 : w 0 = 0
    · by_cases h1 : w 1 = 0
      · refine ⟨⟨![0, w 2, 0, w 3, 0], by simp⟩, ?_⟩
        funext i; fin_cases i <;> simp [φ, h0, h1]
      · refine ⟨⟨![0, w 3 ^ 2 / w 1 ^ 2, w 1, w 2, w 3], ?_⟩, ?_⟩
        · simp; field_simp
        · funext i; fin_cases i <;> simp [φ, h0, h1]
    · refine ⟨⟨![w 0, w 2, w 1, (w 3 ^ 2 + w 0 * w 1 * w 3 - w 1 ^ 2 * w 2) / w 0 ^ 2, w 3], ?_⟩, ?_⟩
      · simp; field_simp; ring
      · funext i; fin_cases i <;> simp [φ, h0]

end count

end P1803

open OMA.S_arxiv_1803_09558_c2 P1803

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_09558_c2.main := by
  intro k _ _
  have h2 := two0 (k := k)
  obtain ⟨a0, a1, a2, a3⟩ := mG (k := k)
  obtain ⟨b0, b1, b2, b3⟩ := mH (k := k)
  refine ⟨⟨fun f => ⟨fun h => ?_, ?_⟩, ?_⟩, ⟨fun f => ⟨fun h => ?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩,
    count1, count2⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := invG f h
    have hle : baseG k ≤ Algebra.adjoin k {x0 k, x1 k, y0 k ^ 2, y1 k ^ 2, u k} :=
      Algebra.adjoin_mono (by intro x; simp; tauto)
    exact Subalgebra.add_mem _ (hle ha)
      (Subalgebra.mul_mem _ (hle hb) (Algebra.subset_adjoin (by simp)))
  · refine deriv_zero (D k) _ ?_ f
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact EA ![0, 0, x0 k, x1 k] rfl rfl _ a0
    · exact EA ![0, 0, x0 k, x1 k] rfl rfl _ a1
    · exact EA ![0, 0, x0 k, x1 k] rfl rfl _ a2
    · exact EA ![0, 0, x0 k, x1 k] rfl rfl _ a3
    · have := Eval ![0, 0, x0 k, x1 k] rfl rfl 0 (Subalgebra.zero_mem _) _ a1 _ a0 0
        (Subalgebra.zero_mem _)
      have e : (0 : Coord k) + x1 k * y0 k + x0 k * y1 k + 0 * (y0 k * y1 k) = u k := by
        unfold u; ring
      rw [e] at this
      refine this.trans ?_
      simp
      linear_combination (x0 k * x1 k) * h2
  · unfold u
    linear_combination (x0 k * y1 k * (x1 k * y0 k)) * h2
  · obtain ⟨a, ha, b, hb, rfl⟩ := invH f h
    have hle : baseH k ≤ Algebra.adjoin k {x0 k, x1 k, n0 k, n1 k, u k} :=
      Algebra.adjoin_mono (by intro x; simp; tauto)
    exact Subalgebra.add_mem _ (hle ha)
      (Subalgebra.mul_mem _ (hle hb) (Algebra.subset_adjoin (by simp)))
  · refine hom_fix (σ k) _ ?_ f
    have hS := SA (x0 k) (x1 k) (Or.inr rfl) (Or.inr rfl)
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact hS _ b0
    · exact hS _ b1
    · exact hS _ b2
    · exact hS _ b3
    · obtain ⟨a, b, c, d⟩ := Sx (x0 k) (x1 k)
      change S k (x0 k) (x1 k) (u k) = u k
      unfold u
      simp only [map_add, map_mul, a, b, c, d]
      linear_combination (x0 k * x1 k) * h2
  · unfold u n0 n1
    linear_combination (x0 k * y1 k * (x1 k * y0 k)) * h2
  · exact fun f hf => uniq _ _ 1 one_ne_zero a0 a1 hG0 f (invG f hf)
  · exact fun f hf => uniq _ (fun f => S k (x0 k) 0 f - f) _ x0ne b0 b1 hH0 f (invH f hf)
