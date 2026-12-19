import Q473Plus.Effect.EliminateTwist
import Q473Plus.Effect.SectionScans
namespace Q473Plus.Effect.Payload
open Atlas
variable {K J S : Type} [Field K] [Field S] [Algebra K S] {n : ℕ} [Fintype J] [Encodable J]
    (test : Formula K (Fin n) → Bool) (G : J → ℕ → FractionPair K n)
    (F : ℤ × ℤ → J → FractionPair K n) (j₀ : J)

def untwistCode (grade : ℤ × ℤ)
    (X W : FractionPair K n × (J → FractionPair K n))
    (hit : ∃ p, twistCheck test G F j₀ p = true) :=
  let p := pairScan (twistCheck test G F j₀) hit
  let u := sectionCode test G F j₀ (p.1,-1) (twistIndex (J := J) p.2 j₀).1
  let combine := fun w x z : FractionPair K n => FractionPair.mul w
    (FractionPair.mul (FractionPair.pow x (-grade.1).toNat) (FractionPair.pow z grade.2.toNat))
  (grade.1.toNat + grade.2.toNat * p.1, combine W.1 X.1 u.1,
    fun j => combine (W.2 j) (X.2 j) (u.2 j))
variable (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ) (enum : ∀ j, ℕ → A j)
    (hg : ∀ j k, representsFraction v (G j k) (enum j k : S))
    (hf : ∀ d j, representsFraction v (F d j) (chartFactor h t d j : S))

variable [DecidableEq S]
variable (onto : ∀ j, Function.Surjective (enum j))
open Filter
variable [DecidableEq J] {l : ℕ} (H : Fin l → S × (∀ j, A j))
include hz hg hf in
set_option maxHeartbeats 1000000 in
theorem untwistCode_correct (q : Fin l) (hh : ∀ i, H i ∈ tupleSpace A h t (1,0)) (hn : (H q).1 ≠ 0)
    (units : ∀ᶠ b : ℕ in Filter.atTop, ∀ j, ∃ y ∈ tupleSpace A h t (b,-1), IsUnit (y.2 j))
    (w : S × (∀ j, A j)) (nz : w.1 ≠ 0)
    (all : ∀ j, ∀ z : A j →ₐ[K] K, z (w.2 j) = 0)
    (grade : ℤ × ℤ) (hw : w ∈ tupleSpace A h t grade) (pos : 0 ≤ grade.2)
    (X W : FractionPair K n × (J → FractionPair K n))
    (hx : representsFraction v X.1 (H q).1 ∧ ∀ j, representsFraction v (X.2 j) ((H q).2 j : S))
    (hc : representsFraction v W.1 w.1 ∧ ∀ j, representsFraction v (W.2 j) (w.2 j : S)) :
    ∃ hit : ∃ p, twistCheck test G F j₀ p = true,
      let c := untwistCode test G F j₀ grade X W hit
      let s := eliminateTwist A h t H j₀ q hh hn enum onto units w nz all grade hw pos
      c.1 = s.1 ∧ representsFraction v c.2.1 s.2.val.1 ∧
        ∀ j, representsFraction v (c.2.2 j) (s.2.val.2 j : S) := by
  obtain ⟨hit,he,hu⟩ := twistCheck_agrees test G F j₀ v hz A h t enum hg hf onto units
  let p := pairScan (twistCheck test G F j₀) hit
  have hr := sectionCode_correct test G F j₀ v hz A h t enum hg hf
    (p.1,-1) (twistIndex (J := J) p.2 j₀).1
  dsimp only [p] at hr
  rw [← hu j₀] at hr
  exact ⟨hit,congrArg (fun b => grade.1.toNat + grade.2.toNat * b) he.symm,
    FractionPair.mul_rep hc.1 (FractionPair.mul_rep (FractionPair.pow_rep hx.1 _)
      (FractionPair.pow_rep hr.1 _)),fun j =>
    FractionPair.mul_rep (hc.2 j) (FractionPair.mul_rep (FractionPair.pow_rep (hx.2 j) _)
      (FractionPair.pow_rep (hr.2 j) _))⟩
end Q473Plus.Effect.Payload
