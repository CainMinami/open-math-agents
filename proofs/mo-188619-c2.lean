import OMAStatements.S_mo_188619_c2

open OMA.S_mo_188619_c2

namespace Descent

def liftPoint (p : K) (g : Bool) : K := if g then p else (1,0)

lemma norm {c : Bool → K} (h : cocycle c) : circle (c true) := by
  have e := congrArg Prod.fst (h.2.2 true true)
  change (c false).1 = _ at e
  rw [h.1] at e
  simp [mulK, act] at e
  unfold circle
  linarith

lemma lift_ok (p : K) (h : circle p) : cocycle (liftPoint p) := by
  have nz : p ≠ (0,0) := by
    rintro rfl
    norm_num [circle] at h
  refine ⟨rfl, ?_, ?_⟩
  · intro g
    cases g <;> simp [liftPoint, nz]
  · intro g k
    unfold circle at h
    cases g <;> cases k <;> simp [liftPoint, act, mulK, Prod.ext_iff]
    constructor <;> linarith

lemma unique {c d : Bool → K} (h : cocycle c) (k : cocycle d)
    (e : c true = d true) : c = d := by
  funext g
  cases g
  · exact h.1.trans k.1.symm
  · exact e

lemma equations {c : Bool → K} (h : cocycle c) (z : K) :
    fixedBy c z ↔ (c true).1*z.1 + (c true).2*z.2 = z.1 ∧
      -(c true).1*z.2 + (c true).2*z.1 = z.2 := by
  simp [fixedBy, Bool.forall_bool, h.1, act, mulK, Prod.ext_iff]

lemma line {c : Bool → K} (h : cocycle c) :
    chord (c true) ≠ (0,0) ∧
    ∀ z : K, fixedBy c z ↔ ∃ r : ℚ, z = r • chord (c true) := by
  have n := norm h
  unfold circle at n
  simp only [equations h, chord]
  generalize c true = p at *
  obtain ⟨x,y⟩ := p
  simp only at n ⊢
  by_cases hx : x = -1
  · subst x
    have hy : y = 0 := by nlinarith
    subst y
    simp only
    refine ⟨by norm_num, ?_⟩
    rintro ⟨a,b⟩
    simp [Prod.ext_iff]
    <;> constructor <;> intros <;> linarith
  · rw [if_neg hx]
    have hn : 1+x ≠ 0 := by intro e; exact hx (by linarith)
    refine ⟨fun e => hn (congrArg Prod.fst e), ?_⟩
    rintro ⟨a,b⟩
    constructor
    · rintro ⟨_,e⟩
      refine ⟨a/(1+x), ?_⟩
      apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
        field_simp <;> linarith
    · rintro ⟨r,e⟩
      rw [e]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      constructor
      · linear_combination r*n
      · ring

lemma positive (a b : ℚ) (h : (a,b) ≠ ((0,0) : K)) : a^2+b^2 ≠ 0 := by
  intro e
  exact h (Prod.ext (show a = 0 by nlinarith) (show b = 0 by nlinarith))

lemma inverseDir (a b : ℚ) (h : (a,b) ≠ ((0,0) : K)) :
    ∃! c, cocycle c ∧ fixedBy c (a,b) := by
  have hn := positive a b h
  let p : K := ((a^2-b^2)/(a^2+b^2), 2*a*b/(a^2+b^2))
  have hp : circle p := by
    unfold circle p
    dsimp
    field_simp
    ring
  have hc := lift_ok p hp
  refine ⟨liftPoint p, ⟨hc, (equations hc _).2 ?_⟩, ?_⟩
  · simp only [liftPoint, if_true, p]
    constructor <;> field_simp <;> ring
  · rintro c ⟨k,f⟩
    obtain ⟨u,v⟩ := (equations k _).1 f
    apply unique k hc
    change c true = p
    apply Prod.ext
    · apply (eq_div_iff hn).2
      linear_combination a*u - b*v
    · apply (eq_div_iff hn).2
      linear_combination b*u + a*v

end Descent

open Descent

theorem OMA.solution : type_of% @OMA.S_mo_188619_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p
    constructor
    · intro h
      exact ⟨liftPoint p, ⟨lift_ok p h, rfl⟩, fun _ k => unique k.1 (lift_ok p h) k.2⟩
    · rintro ⟨c, ⟨h,rfl⟩, _⟩
      exact Descent.norm h
  · intro c h
    obtain ⟨nz,e⟩ := line h
    exact ⟨⟨_, nz, (e _).2 ⟨1, (one_smul ℚ _).symm⟩⟩, e⟩
  · rintro ⟨a,b⟩
    exact inverseDir a b
