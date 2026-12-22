import Q473Plus.Effect.AffineOpenGI
import Q473Plus.Effect.NontrivialOpen
import Q473Plus.Effect.FiberSpread
import Q473Plus.Effect.EquationFiber
import Q473Plus.Effect.ChartComposite
namespace Q473Plus.Effect.RelativeConstants
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
set_option maxHeartbeats 1200000
variable {A B C K : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B]
    [CommRing C] [Algebra A B] [Algebra A C] [Field K] [Algebra A K] [IsFractionRing A K]
    [IsNoetherianRing A] [Algebra.FiniteType A B] [Algebra.FiniteType A C]
theorem spread_nonempty_basic (inj : Function.Injective (algebraMap A B))
    (x : K ⊗[A] B) (y : K ⊗[A] C) (hx : x ≠ 0)
    (e : Localization.Away x ≃ₐ[K] Localization.Away y) :
    ∃ (b : B) (c : C) (a : A), a ≠ 0 ∧ b ≠ 0 ∧
      ∀ (E : Type) [Field E] [Algebra A E], algebraMap A E a ≠ 0 →
      Nontrivial (Localization.Away ((1 : E) ⊗ₜ[A] b)) ∧
      Nonempty (Localization.Away ((1 : E) ⊗ₜ[A] b) ≃ₐ[E]
        Localization.Away ((1 : E) ⊗ₜ[A] c)) := by
  obtain ⟨b,c,a,ha,hb,_,he⟩ := spread_basic x y e
  have bn : b ≠ 0 := by
    intro h
    rw [h,TensorProduct.tmul_zero] at hb
    obtain ⟨u,hu⟩ := hb
    exact hx (hu.symm.trans (zero_mul _))
  have bi : Function.Injective (algebraMap A (Localization.Away b)) := by
    rw [IsScalarTower.algebraMap_eq A B (Localization.Away b)]
    have sub : Submonoid.powers b ≤ nonZeroDivisors B := by
      rintro _ ⟨n,rfl⟩
      exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n bn)
    exact (IsLocalization.injective (Localization.Away b) sub).comp inj
  have : Algebra.FiniteType A (Localization.Away b) :=
    Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  obtain ⟨d,hd,hu⟩ := nontrivial_open A (Localization.Away b) bi
  refine ⟨b,c,a*d,mul_ne_zero ha hd,bn,?_⟩
  intro E _ _ hn
  rw [map_mul,mul_ne_zero_iff] at hn
  have := hu E hn.2
  exact ⟨(IsLocalization.Away.tensorProductEquivTMulRight A E b (Localization.Away b)).injective.nontrivial,
    he E hn.1⟩
#print axioms spread_nonempty_basic
end Q473Plus.Effect.RelativeConstants
