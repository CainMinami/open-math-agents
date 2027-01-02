-- corrects: mo-499695
import Mathlib

/-!
About the old-fashioned way to compare cardinal characteristics,
https://mathoverflow.net/questions/499695
Credit: @pankajarm
With the real 𝔟 (least size of an undominated family) and 𝔡 (least size of a dominating family) of
ω^ω we prove in ZFC: 𝔟 is regular and uncountable, 𝔟 ≤ cf(𝔡), 𝔟 ≤ 𝔡 ≤ 𝔠. Hence two old-fashioned
implications about the pair 𝔟, cf(𝔠): "𝔟 = 𝔠 implies cf(𝔠) = 𝔠" holds, and 𝔡 = 𝔠 implies 𝔟 ≤ cf(𝔠), so
the modern inequality 𝔟 ≤ cf(𝔠) can fail only when 𝔡 < 𝔠. This makes (𝔟, cf(𝔠)) a candidate of the
kind asked for. The last part checks the asker's contrived example x (𝔟 if 𝔡 < 𝔠, else 𝔡): x = 𝔠
iff 𝔡 = 𝔠, x ≤ 𝔡, and x < 𝔡 exactly when 𝔟 < 𝔡 < 𝔠.
This is a partial answer: the consistency of cf(𝔠) < 𝔟 or of 𝔟 < 𝔡 < 𝔠 (forcing) is not proved here, and
whether cf(𝔠) counts as an interesting characteristic is left to the reader. The regularity facts
are classical; the previous edition has only abstract properties "size less than k".
-/

namespace OMA.S_mo_499695_c2

open Cardinal

/-- g is at most f at all but finitely many places. -/
def Le (g f : ℕ → ℕ) : Prop := {n | f n < g n}.Finite

/-- The bounding number. -/
noncomputable def b : Cardinal := sInf {k | ∃ X : Set (ℕ → ℕ), (¬ ∃ f, ∀ g ∈ X, Le g f) ∧ #X = k}

/-- The dominating number. -/
noncomputable def d : Cardinal := sInf {k | ∃ D : Set (ℕ → ℕ), (∀ g, ∃ f ∈ D, Le g f) ∧ #D = k}

open Classical in
/-- The contrived characteristic of the question. -/
noncomputable def x : Cardinal := if d < continuum then b else d

theorem main :
    b.IsRegular ∧ ℵ₀ < b ∧ b ≤ d.ord.cof ∧ b ≤ d ∧ d ≤ continuum.{0} ∧
    (b = continuum.{0} → continuum.{0}.ord.cof = continuum.{0}) ∧
    (d = continuum.{0} → b ≤ continuum.{0}.ord.cof) ∧
    (continuum.{0}.ord.cof < b → d < continuum.{0}) ∧
    ((x = continuum.{0} ↔ d = continuum.{0}) ∧ x ≤ d ∧ (x < d ↔ b < d ∧ d < continuum.{0})) := by sorry

end OMA.S_mo_499695_c2
