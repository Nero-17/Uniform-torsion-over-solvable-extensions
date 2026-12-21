import MainAffineRegular934
import MainRegularPowers934
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false

theorem mainComplexWitness984 {b : ℕ} {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [IsProper π]
    (refs : SchemeCitations) (dim : ℕ) (hd : 0 < dim) (dimension : topologicalKrullDim X = dim)
    (general : ∃ D, fixedCanonical π D ∧ ratioDimension π D = dim) :
    ∃ (F : CanonicalFrames934 π g) (e : ℕ), 0 < e ∧
      (∀ j, IsAffineOpen (F.U j)) ∧
      (∀ k : ℕ, frameRegular934 π g F (e+k*e)) ∧
      RegularCanonicalCover934 π g := by
  obtain ⟨D,can,gen⟩ := general
  obtain ⟨F,_,aff,e,he,reg⟩ := mainAffineRegular934 π g refs D can dim hd dimension gen
  exact ⟨F,e,he,aff,frameRegularPowers934 π g F e reg,
    .mk F.U F.ne F.idx F.sub F.D F.can F.f F.cover F.i ⟨e,he,reg⟩⟩

theorem mainSpecializeNonzero984 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {ι κ : Type} [Fintype ι] (φ : R →+* S) (M : κ → ι → R) (v : ι → R)
    (h : ∀ j, ∑ i, M j i * v i = 0)
    (i₀ : ι) (a : R) (ha : a * v i₀ = 1) :
    (fun i => φ (v i)) ≠ 0 ∧ ∀ j, ∑ i, φ (M j i) * φ (v i) = 0 := by
  constructor
  · intro hz
    have hi : φ (v i₀) = 0 := congrFun hz i₀
    have he := congrArg φ ha
    rw [map_mul,hi,mul_zero,map_one] at he
    exact zero_ne_one he
  · intro j
    simpa only [map_sum,map_mul,map_zero] using congrArg φ (h j)

#print axioms mainComplexWitness984
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
