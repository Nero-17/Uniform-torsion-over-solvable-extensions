import Q473Plus.Effect.StepGeometry
import Q473Plus.Effect.DescendOpen
import Q473Plus.Effect.VerifiedCount
import Q473Plus.Effect.RankComplete
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)

open CategoryTheory.Limits
theorem descended_step (a : Subtype P) [Smooth a.val.family.π]
    [IrreducibleSpace a.val.family.B]
    (n r d : ℕ) (hr : a.val.r = r+1) (hd : a.val.d = d+1)
    (dim : topologicalKrullDim a.val.family.B ≤ d)
    {L : Type} [Field L] (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    {Y T : Scheme.{0}}
    (j : Y ⟶ pullback (a.val.family.powers.q n ≫ a.val.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    (Z : Set T) (closed : IsClosed Z) (proper : Zᶜ.Nonempty)
    (cover : ∀ y : Spec (CommRingCat.of L) ⟶ T, y ≫ t = 𝟙 _ →
      y (IsLocalRing.closedPoint L) ∈ Z)
    (D : ℕ → ℕ) (bound : ∀ i < n, topologicalKrullDim (a.val.family.powers.W i) < D i)
    (irr : ∀ i < n, ∀ b, IrreducibleSpace ↥(a.val.family.powers.p i ⁻¹' {b}))
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.val.family.powers.p i ⁻¹' {b}) ≤ r)
    (baseOK : ∀ V ho hn, P (a.val.baseChild V d hd dim ho hn).val)
    (fibOK : ∀ V i bd ho proj hi hf, i < n →
      P (a.val.fibreChild V r hr i (D i) bd ho proj hi hf).val) :
    ∃ s, geometricStep P a s ∧ Candidate.decreases (measure P) a s = true := by
  obtain ⟨U,op,ne,avoid⟩ := power_open (a.val.family.powers.q n ≫ a.val.family.t)
    f j p t compat Z closed proper cover
  exact power_step_geometry P a n r d hr hd dim U op ne avoid D bound irr fib baseOK fibOK
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
