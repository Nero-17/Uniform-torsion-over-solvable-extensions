import Q473Plus.Effect.EquationTarget
import Q473Plus.Effect.VanishingRange
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
noncomputable section
variable {K : Type} [Field K] {n : ℕ} {X Y : Scheme.{0}}

theorem baseRing_app (π : X ⟶ Spec (CommRingCat.of K)) (f : Y ⟶ X) (V : X.Opens) (a : K) :
    f.app V (baseRing π V a) = baseRing (f ≫ π) (f ⁻¹ᵁ V) a := by
  unfold baseRing
  simp only [CommRingCat.hom_comp,RingHom.comp_apply,Scheme.Hom.comp_appTop]
  have h := f.naturality (homOfLE (show V ≤ ⊤ from le_top)).op
  exact ConcreteCategory.congr_hom h _

theorem ambientEquation_app (i : Fin n) (p : Formula K (Fin n))
    (f : Y ⟶ targetAmbient K n) :
    letI := (baseRing (f ≫ ambientBase K n) (f ⁻¹ᵁ ambientPatch K i)).toAlgebra
    f.app _ (ambientEquation i p) =
      chartExpression (R := Γ(Y,f ⁻¹ᵁ ambientPatch K i)) (fun j => (f ≫ ambientProjection K n).app _ (coordRatio j i)) p := by
  let _ := (baseRing (f ≫ ambientBase K n) (f ⁻¹ᵁ ambientPatch K i)).toAlgebra
  let _ := (baseRing (ambientBase K n) (ambientPatch K i)).toAlgebra
  let v : Γ(targetAmbient K n,ambientPatch K i) →ₐ[K] Γ(Y,f ⁻¹ᵁ ambientPatch K i) :=
    { (f.app _).hom with commutes' := baseRing_app (ambientBase K n) f _ }
  exact ring_expression_map v (fun j => (ambientProjection K n).app _ (coordRatio j i)) p

variable (E : Fin n → List (Formula K (Fin n)))
theorem target_range : Set.range (targetInclusion E) = (targetSupport E : Set _) :=
  Degree.vanishing_range _

theorem target_missing (i : Fin n) (p : Formula K (Fin n)) (hp : p ∈ E i) :
    targetInclusion E ⁻¹ᵁ (targetAmbient K n).basicOpen (ambientEquation i p) = ⊥ := by
  apply bot_unique
  intro x hx
  have mem : targetInclusion E x ∈ targetSupport E :=
    (show targetInclusion E x ∈ (targetSupport E : Set _) by rw [← target_range]; exact ⟨x,rfl⟩)
  exact ((target_mem_support E _).mp mem i p hp hx).elim
end
end Q473Plus.Effect.Payload
