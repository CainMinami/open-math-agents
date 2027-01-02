import OMAStatements.S_mo_351421_c2

section
open OMA.S_mo_351421_c2 Finset

namespace KeelProof

variable {n : ℕ}

def E : Coeff n →ₗ[ℤ] Coeff n :=
  ⟨⟨expandPairs, fun _ _ => by ext; simp [expandPairs, sum_add_distrib]⟩,
    fun _ _ => by ext; simp [expandPairs, mul_sum]⟩

def Q (n : ℕ) : Submodule ℤ (Coeff n) := LinearMap.eqLocus E .id

lemma pair (f : Coeff n) {T : Finset (Fin n)} (h : T.card = 2) : expandPairs f T = f T := by
  simp [expandPairs, ← h]

lemma fixed {f : Coeff n} (hf : f ∈ Q n) : E f = f := hf

lemma idem (f : Coeff n) : E f ∈ Q n :=
  show E (E f) = E f from funext fun _ => sum_congr rfl fun _ h => pair f (mem_powersetCard.1 h).2

lemma single {i j : Fin n} (h : i ≠ j) : E (Pi.single {i,j} 1) = edge i j := by
  ext
  simp [E, expandPairs, edge, sum_pi_single', card_pair h, insert_subset_iff]

lemma edge_mem {i j : Fin n} (h : i ≠ j) : edge i j ∈ Q n := single h ▸ idem _

lemma span_mem {f : Coeff n} (hf : f ∈ Q n) :
    f ∈ Submodule.span ℤ {f | ∃ i j : Fin n, i ≠ j ∧ f = edge i j} := by
  have : E f = ∑ T ∈ univ.powersetCard 2, f T • E (Pi.single T 1) := by
    ext S
    simp [E, expandPairs, sum_pi_single', -mem_powersetCard,
      inter_eq_right.2 (powersetCard_mono (subset_univ S))]
  rw [← fixed hf, this]
  refine sum_mem fun T hT => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  obtain ⟨i,j,h,rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hT).2
  exact ⟨i,j,h,single h⟩

lemma small {f : Coeff n} (hf : f ∈ Q n) (S : Finset (Fin n)) (hs : S.card < 2) : f S = 0 := by
  rw [← fixed hf]
  simp [E, expandPairs, powersetCard_eq_empty.2 hs]

lemma expand_act (g : Equiv.Perm (Fin n)) (f : Coeff n) : E (relabel g f) = relabel g (E f) := by
  ext
  simp [E, expandPairs, relabel, powersetCard_map]

lemma relabel_Q (g : Equiv.Perm (Fin n)) {f : Coeff n} (hf : f ∈ Q n) : relabel g f ∈ Q n :=
  (expand_act g f).trans (congrArg (relabel g) hf)

def bit (i : Fin n) (S : Finset (Fin n)) : ℤ := if i ∈ S then 1 else 0

lemma edge_diff (i j : Fin n) (S : Finset (Fin n)) :
    edge i j S - edge i j Sᶜ = bit i S + bit j S - 1 := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [edge, bit, hi, hj]

lemma keel_sub : K n ≤ Q n ⊓ LinearMap.eqLocus (.funLeft ℤ ℤ compl) .id :=
  Submodule.span_le.2 fun _ ⟨i,j,k,l,hij,hik,_,_,hjl,hkl,hr⟩ => by
    subst hr
    refine ⟨sub_mem (sub_mem (add_mem (edge_mem hij) (edge_mem hkl)) (edge_mem hik)) (edge_mem hjl),
      funext fun S => ?_⟩
    simp [LinearMap.funLeft_apply]
    linarith only [edge_diff i j S, edge_diff k l S, edge_diff i k S, edge_diff j l S]

def tri (o i j : Fin n) : Coeff n := edge o i + edge o j - edge i j

lemma edge_comm (i j : Fin n) : edge i j = edge j i := by
  ext
  simp [edge, and_comm]

lemma tri_step {o i j k : Fin n} (hi : i ≠ o) (hj : j ≠ o) (hk : k ≠ o)
    (hij : i ≠ j) (hik : i ≠ k) : tri o i j - tri o i k ∈ K n := by
  obtain rfl | h := eq_or_ne j k
  · simp
  refine Submodule.subset_span ⟨o,j,k,i,hj.symm,hk.symm,hi.symm,h,hij.symm,hik.symm,?_⟩
  rw [tri, tri, edge_comm k i, edge_comm j i]
  abel

lemma tri_rel {o p q i j : Fin n} (hp : p ≠ o) (hq : q ≠ o) (hpq : p ≠ q)
    (hi : i ≠ o) (hj : j ≠ o) (hij : i ≠ j) : tri o i j - tri o p q ∈ K n := by
  obtain rfl | h := eq_or_ne i p
  · exact tri_step hp hj hq hij hpq
  have e : tri o i p = tri o p i := by rw [tri, tri, edge_comm i, add_comm]
  simpa only [e, sub_add_sub_cancel] using
    add_mem (tri_step hi hj hp hij h) (tri_step hp hi hq h.symm hpq)

def col (o p q i : Fin n) : Coeff n := if i = o then tri o p q else edge o i

lemma edge_rel {o p q i j : Fin n} (hp : p ≠ o) (hq : q ≠ o) (hpq : p ≠ q) (hij : i ≠ j) :
    edge i j - (col o p q i + col o p q j - tri o p q) ∈ K n := by
  obtain rfl | hi := eq_or_ne i o
  · simp [col, hij.symm]
  obtain rfl | hj := eq_or_ne j o
  · simp [col, hi, edge_comm i]
  convert neg_mem (tri_rel hp hq hpq hi hj hij) using 1
  simp [col, hi, hj, tri]
  abel

def ev (S : Finset (Fin n)) : Coeff n →ₗ[ℤ] ℤ := .proj S

def deg (i : Fin n) : Coeff n →ₗ[ℤ] ℤ := ev univ - ev {i}ᶜ

def liftDeg (o p q : Fin n) (d : Fin n → ℤ) (m : ℤ) : Coeff n :=
  ∑ i, d i • col o p q i - m • tri o p q

def skew (S : Finset (Fin n)) : Coeff n →ₗ[ℤ] ℤ := ev S - ev Sᶜ

lemma deg_edge {i j : Fin n} (h : i ≠ j) (t : Fin n) :
    deg t (edge i j) = (if i = t then 1 else 0) + (if j = t then 1 else 0) := by
  by_cases hi : i = t <;> by_cases hj : j = t <;> simp_all [deg, ev, edge, eq_comm]

lemma edge_univ (i j : Fin n) : edge i j univ = 1 := by simp [edge]

lemma normal {o p q : Fin n} (hp : p ≠ o) (hq : q ≠ o) (hpq : p ≠ q) {f : Coeff n} (hf : f ∈ Q n) :
    f - liftDeg o p q (deg · f) (f univ) ∈ K n := by
  have := (Submodule.span_le (p := (K n).comap (LinearMap.id - (Fintype.linearCombination ℤ (col o p q) ∘ₗ .pi deg -
      (ev univ).smulRight (tri o p q))))).2 (fun _ hx => by
    obtain ⟨i,j,h,rfl⟩ := hx
    simpa [ev, deg_edge h, edge_univ, Fintype.linearCombination_apply, add_smul, ite_smul,
      sum_add_distrib] using edge_rel hp hq hpq h) (span_mem hf)
  simpa [liftDeg, ev, Fintype.linearCombination_apply] using this

lemma skew_eq {f : Coeff n} (hf : f ∈ Q n) (S : Finset (Fin n)) :
    skew S f = ∑ i ∈ S, deg i f - f univ := by
  have := LinearMap.eqOn_span (f := skew S) (g := ∑ i ∈ S, deg i - ev univ)
    (fun _ hx => by
      obtain ⟨i,j,h,rfl⟩ := hx
      simp [skew, ev, edge_diff, bit, deg_edge h, sum_add_distrib, edge_univ]) (span_mem hf)
  simpa [ev] using this

lemma flat {f : Coeff n} (hf : f ∈ Q n) (hs : SymmetricCut f) : f univ = 0 ∧ ∀ i, deg i f = 0 := by
  have h0 (S : Finset (Fin n)) (h : S.card < 2) : f Sᶜ = 0 := (hs S).trans (small hf S h)
  have hu : f univ = 0 := by simpa using h0 ∅
  exact ⟨hu, fun i => by simp [deg, ev, hu, h0]⟩

lemma presentation {o p q : Fin n} (hp : p ≠ o) (hq : q ≠ o) (hpq : p ≠ q) {f : Coeff n}
    (hf : f ∈ Q n) (hs : SymmetricCut f) : f ∈ K n := by
  simpa [liftDeg, flat hf hs] using normal hp hq hpq hf

lemma map_complement (g : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Sᶜ.map g.toEmbedding = (S.map g.toEmbedding)ᶜ := by
  ext
  simp [mem_map_equiv]

lemma vanishing {o p q : Fin n} (hp : p ≠ o) (hq : q ≠ o) (hpq : p ≠ q)
    (z : Equiv.Perm (Fin n) → Coeff n) (hz : ∀ g, Boundary (z g))
    (hc : ∀ g h, z (g * h) - z g - relabel g (z h) ∈ K n) :
    ∃ b : Coeff n, Boundary b ∧ ∀ g, z g - (b - relabel g b) ∈ K n := by
  let w g := z g - E (z g)
  have hw (g h) : w (g*h) = w g + relabel g (w h) := by
    have he := fixed (keel_sub (hc g h)).1
    rw [map_sub, map_sub, expand_act] at he
    show z (g*h) - E (z (g*h)) = z g - E (z g) + (relabel g (z h) - relabel g (E (z h)))
    linear_combination -he
  choose k hk using fun S => Finite.exists_max (w · S)
  let A : Coeff n := fun S => w (k S) S
  have hA g : z g - (A - relabel g A) ∈ Q n := by
    have : w g = A - relabel g A := by
      ext S
      have ha := hk S (g * k (S.map g.symm.toEmbedding))
      have hb := hk (S.map g.symm.toEmbedding) (g⁻¹ * k S)
      have hc := congrFun (hw g (g⁻¹ * k S)) S
      rw [mul_inv_cancel_left] at hc
      simp only [hw g (k _), A, Pi.add_apply, Pi.sub_apply, relabel] at ha hb hc ⊢
      omega
    rw [← this, sub_sub_cancel]
    exact idem _
  have inv (S T : Finset (Fin n)) (h : S.card = T.card) :
      skew S A - ∑ i ∈ S, skew {i} A = skew T A - ∑ i ∈ T, skew {i} A := by
    obtain ⟨σ,rfl⟩ := Equiv.Perm.exists_map_finset_eq S T h
    obtain ⟨f,hf⟩ : ∃ f, f = z σ.symm - (A - relabel σ.symm A) := ⟨_, rfl⟩
    have key := skew_eq (hf ▸ hA σ.symm : f ∈ Q n)
    have hu : z σ.symm univ = 0 := by simpa using ((hz _).1 ∅).trans (hz _).2.1
    have hfu : f univ = 0 := by simp [hf, relabel, hu]
    have hs U : skew U f = skew (U.map σ.toEmbedding) A - skew U A := by
      simp [hf, skew, ev, relabel, map_complement, (hz σ.symm).1 U]
      ring
    have hd i : deg i f = skew {i} f := by simp [key {i}, hfu]
    have := key S
    simp only [hfu, hd, hs, map_singleton, sum_sub_distrib] at this
    rw [sum_map]
    omega
  obtain ⟨c,m,hm⟩ : ∃ c m : ℤ, ∑ i, (skew {i} A - c) = 2 * m := by
    obtain ⟨t, rfl | rfl⟩ := n.even_or_odd'
    · obtain ⟨S,-,hS⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (2*t)))) (n := t) (by simp; omega)
      have := inv S Sᶜ (by rw [card_compl, Fintype.card_fin]; omega)
      have ha : skew Sᶜ A = -skew S A := by simp [skew, ev]
      have := sum_add_sum_compl S (skew {·} A)
      exact ⟨0, ∑ i ∈ S, skew {i} A - skew S A, by simp; omega⟩
    · exact ⟨∑ i, skew {i} A, -t * ∑ i, skew {i} A, by simp [sum_sub_distrib]; ring⟩
  have ht : tri o p q ∈ Q n := sub_mem (add_mem (edge_mem hp.symm) (edge_mem hq.symm)) (edge_mem hpq)
  let R := liftDeg o p q (fun i => skew {i} A - c) m
  have hR : R ∈ Q n := sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _
    (by unfold col; split; exacts [ht, edge_mem (Ne.symm ‹_›)])) (Submodule.smul_mem _ _ ht)
  have hRs S : skew S R = ∑ i ∈ S, (skew {i} A - c) - m := by
    have h1 : skew S (tri o p q) = 2 * bit o S - 1 := by
      simp only [tri, map_sub, map_add]
      simp [skew, ev, edge_diff]
      ring
    have h2 i : skew S (col o p q i) = bit i S + (bit o S - 1) := by
      unfold col
      split
      · subst i; rw [h1]; ring
      · simp [skew, ev, edge_diff]; ring
    simp only [R, liftDeg, map_sub, map_sum, map_smul, h1, h2, smul_eq_mul, mul_add, sum_add_distrib,
      ← sum_mul, hm]
    generalize bit o S = x
    simp [bit]
    ring
  have hD (S T : Finset (Fin n)) (h : S.card = T.card) : skew S (A - R) = skew T (A - R) := by
    simp only [map_sub, hRs, sum_sub_distrib, sum_const, h]
    linarith only [inv S T h]
  let D := A - R
  let b : Coeff n := fun S => if S.card < 2 ∨ Sᶜ.card < 2 then 0 else min (D S) (D Sᶜ)
  have hb S : b Sᶜ = b S := by simp only [b, compl_compl, or_comm, min_comm]
  refine ⟨b, ⟨hb, by simp [b], by simp [b]⟩, fun g => ?_⟩
  have hQ : z g - (D - relabel g D) ∈ Q n := by
    convert add_mem (hA g) (sub_mem hR (relabel_Q g hR)) using 1
    show _ - (A - R - (relabel g A - relabel g R)) = _
    abel
  have e : b - relabel g b = D - relabel g D := by
    funext S
    have hz0 (U : Finset (Fin n)) (hu : U.card < 2) : D U = D (U.map g.symm.toEmbedding) := by
      have h0 : z g U = 0 := by
        interval_cases h : U.card
        · rw [card_eq_zero.1 h]; exact (hz g).2.1
        · obtain ⟨i,rfl⟩ := card_eq_one.1 h; exact (hz g).2.2 i
      have := small hQ U hu
      simp [relabel, h0] at this
      omega
    have h1 : skew S D = skew (S.map g.symm.toEmbedding) D := hD _ _ (card_map _).symm
    have h2 : (S.map g.symm.toEmbedding)ᶜ.card = Sᶜ.card := by rw [← map_complement, card_map]
    simp [skew, ev] at h1
    simp only [Pi.sub_apply, relabel, b, card_map, h2]
    split_ifs with h
    · obtain h | h := h
      · have := hz0 S h; omega
      · have := hz0 Sᶜ h; rw [map_complement] at this; omega
    · omega
  refine presentation hp hq hpq (e ▸ hQ) fun S => ?_
  simp [relabel, map_complement, (hz g).1 S, hb]

end KeelProof

open KeelProof

theorem OMA.solution : type_of% @OMA.S_mo_351421_c2.main := by
  intro n hn
  obtain ⟨o,p,q,hp,hq,hpq⟩ : ∃ o p q : Fin n, p ≠ o ∧ q ≠ o ∧ p ≠ q :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp⟩
  refine ⟨fun r hr => ?_, fun a => ⟨fun _ => pair a, ?_, fun g => expand_act g a⟩, vanishing hp hq hpq⟩
  · obtain ⟨hQ, hs⟩ := keel_sub hr
    have hb : Boundary r := ⟨congrFun hs, small hQ ∅ (by simp), fun i => small hQ {i} (by simp)⟩
    exact ⟨hb, hQ, fun g => presentation hp hq hpq (relabel_Q g hQ) fun S => by
      simp [relabel, map_complement, hb.1 _]⟩
  have hf : expandPairs a ∈ Q n := idem a
  have he i : incidence a i = deg i (expandPairs a) := by
    have : ({i}ᶜ : Finset (Fin n)).powersetCard 2 = (univ.powersetCard 2).filter (i ∉ ·) := by
      ext; simp [and_comm]
    simp [incidence, deg, ev, expandPairs, this, ← sum_filter, eq_sub_iff_add_eq, sum_filter_add_sum_filter_not]
  simp only [he]
  refine ⟨fun h => (flat (keel_sub h).1 (congrFun (keel_sub h).2)).2, fun hd => ?_⟩
  have h := skew_eq hf univ
  simp [skew, ev, hd, small hf ∅ (by simp)] at h
  have hu : expandPairs a univ = 0 := by omega
  simpa [liftDeg, hd, hu] using normal hp hq hpq hf

end
