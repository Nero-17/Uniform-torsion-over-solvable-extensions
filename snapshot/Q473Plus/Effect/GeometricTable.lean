import Q473Plus.Effect.TableDisc
import Q473Plus.Effect.EffectivePrime
import Q473.Main.GroundColeman

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Division Q473.GroupTheory Q473.Rank Q473Plus.Lie.Primes CornerTransport
open Q473.PolarBridge AlgebraicGeometry

noncomputable def matrixActionRing {R H : Type} [Ring R] [AddCommGroup H] {k : ℕ}
    (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (Fin k → ℤ)) :
    R →+* Matrix (Fin k) (Fin k) ℤ where
  __ := matrixAction ρ b
  map_one' := by
    change matrixAction ρ b 1 = 1
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨x,hx⟩ := b.surjective (Pi.single i 1)
    rw [← hx, matrixAction_mulVec, map_one, Matrix.one_mulVec]
    rfl
  map_mul' := by
    intro a c
    change matrixAction ρ b (a*c) = matrixAction ρ b a * matrixAction ρ b c
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨w,hw⟩ := b.surjective (Pi.single i 1)
    rw [← hw,← Matrix.mulVec_mulVec]
    simp only [matrixAction_mulVec,map_mul]
    rfl

theorem geometric_table {g d rankCap : ℕ} (comparison : ComplexComparisonAll)
    {catalog : (s : ℕ) → Finset (ProductTable s)}
    (coverage : ∀ j : ProductEntry g (d * 3 ^ ((2*g)^4)),
      ∃ k ≤ rankCap, ∃ E : Coordinates (1 : productOrder j) k,
        regularCoefficients E ∈ catalog k) (i : Member g d) :
    ∃ k ≤ rankCap, ∃ E : Coordinates (1 : MemberOrder i) k,
      regularCoefficients E ∈ catalog k := by
  obtain ⟨F,hF,_,_,hd,eq,_⟩ := member_end_field_bound i (chosenHomology comparison i)
    (chosenTorus comparison i).faithful (chosenTorus comparison i).rank
  let : NumberField F := NumberField.of_module_finite i.K F
  have hi : IsIntegralHom (baseSpecMap F) := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap i.K F)))
    apply IsIntegralHom.SpecMap_iff.mpr
    change (algebraMap i.K F).IsIntegral
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have hs : Surjective (baseSpecMap F) := by
    refine ⟨fun y => ⟨(show PrimeSpectrum F from ⟨⊥, inferInstance⟩), ?_⟩⟩
    exact Subsingleton.elim (α := PrimeSpectrum i.K) _ _
  obtain ⟨B, dim⟩ := @exists_integral_pullback i.K ↥F _ _ i.variety (baseSpecMap F) hi hs
  let j : ProductEntry g (d * 3 ^ ((2*g)^4)) := ⟨↥F,B.variety,(dim.trans i.dimension).le,hd⟩
  have equiv : Nonempty (MemberOrder i ≃+* productOrder j) := by
    change Nonempty (↥(geometricEndRing i.variety) ≃+* ↥(fixedEndRing B.variety ⊥))
    rw [← eq]
    exact ⟨(naturalFieldRingEquiv F B).symm.trans (naturalFixedRingEquiv B.variety)⟩
  obtain ⟨e⟩ := equiv
  obtain ⟨k,hk,E,hE⟩ := coverage j
  exact ⟨k,hk,pullCoordinates e E,by rwa [pull_table]⟩

end Q473Plus.Effect.RankTables
