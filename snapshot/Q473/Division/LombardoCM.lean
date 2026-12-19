import Q473.Division.LombardoExact
import Q473.ModelBridge.SimpleOrder
import Q473.DepthBridge.PullbackModel
import Q473.DepthBridge.NaturalColeman
import Q473.DepthBridge.GroundRepresented

/-! The geometric CM condition in Lombardo's theorem. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace Q473.Division
open Q473.Variety Q473.DepthBridge Q473.ModelBridge

/-- Evaluation on closed points identifies actual natural endomorphisms
with the represented order used for isogeny conjugation. -/
def naturalEquivSimpleOrder {L : Type} [Field L] [IsAlgClosed L] (B : AbelianVariety L) :
    B.NaturalEnd ≃+* ↥(simpleOrder B) := by
  let ev : B.NaturalEnd →+* ↥(simpleOrder B) := {
    toFun := fun u => simpleEnd B ((groundMapEquivNatural B).symm u)
    map_zero' := rfl
    map_one' := rfl
    map_add' := fun _ _ => rfl
    map_mul' := fun _ _ => rfl }
  refine RingEquiv.ofBijective ev ⟨?_, ?_⟩
  · intro u v huv
    apply (groundMapEquivNatural B).symm.injective
    exact groundMap_ext _ _ (congrArg Subtype.val huv)
  · intro x
    obtain ⟨f, hf⟩ := x.property
    exact ⟨groundMapEquivNatural B f, Subtype.ext hf⟩

/-- On a geometric base change, the rational endomorphism algebra contains
a finite étale subalgebra of dimension twice the dimension of the variety.
The order consists of the actions of all geometric endomorphisms. -/
def GeometricCMType {F : Type} [Field F] (Y : AbelianVariety F) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : IsAlgClosure F L)
    (P : PullbackModel Y (Spec.map (CommRingCat.ofHom (algebraMap F L))))
    (E : Type) (_ : CommRing E) (_ : Algebra ℚ E) (_ : FiniteDimensional ℚ E)
    (_ : Algebra.Etale ℚ E) (φ : E →ₐ[ℚ] (ℚ ⊗[ℤ] P.variety.NaturalEnd)),
    Module.finrank ℚ E = 2 * Y.dim ∧ Function.Injective φ

theorem geometricCMType_of_field {F L : Type} [Field F] [Field L] [Algebra F L]
    [IsAlgClosure F L] {Y : AbelianVariety F}
    (P : PullbackModel Y (Spec.map (CommRingCat.ofHom (algebraMap F L))))
    (E : Type) [Field E] [NumberField E] (degree : Module.finrank ℚ E = 2 * Y.dim)
    (φ : E →ₐ[ℚ] (ℚ ⊗[ℤ] ↥(simpleOrder P.variety))) (inj : Function.Injective φ) :
    GeometricCMType Y := by
  have et : Algebra.Etale ℚ E := ⟨Algebra.FormallyEtale.of_isSeparable ℚ E,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  let e := Algebra.TensorProduct.congr (AlgEquiv.refl : ℚ ≃ₐ[ℚ] ℚ)
    (naturalEquivSimpleOrder P.variety).symm.toIntAlgEquiv
  exact ⟨L, inferInstance, inferInstance, inferInstance, P, E, inferInstance,
    inferInstance, inferInstance, et, e.toAlgHom.comp φ, degree, e.injective.comp inj⟩

/-- Lombardo, Math. Res. Lett. 25 (2018), p. 1894, Theorem 1.4.
The condition on the division field is the pro-p condition alone. -/
def LombardoCM : Prop :=
  ∀ degree dimension : ℕ, 0 < degree → 0 < dimension →
    ∃ bound : ℕ, ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ degree →
      ∀ (Y : AbelianVariety F), Y.dim = dimension → GeometricCMType Y →
        ∀ (p : ℕ) [Fact p.Prime], RasmussenTamagawaCondition Y p → p ≤ bound

end Q473.Division
