import Q473Plus.Effect.PresentedEmpty
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
open scoped Classical
variable {X : Scheme.{0}} {K R : Type} [Field K] [NumberField K]
  [CommRing R] [Algebra K R] (π : X ⟶ Spec (CommRingCat.of K))
  (j : Spec (CommRingCat.of R) ⟶ X) {n m u w : ℕ}

abbrev descentPoint (E : IntermediateField K (AlgebraicClosure K)) :=
  {z : Spec (CommRingCat.of E) ⟶ X //
    z ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K E))}

structure MinimalDescent (y : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X) where
  F : IntermediateField K (AlgebraicClosure K)
  num : NumberField F
  finite : Module.Finite K F
  desc : descentPoint π F
  extends_eq : Spec.map (CommRingCat.ofHom F.val.toRingHom) ≫ desc.val = y
  minimal (E : IntermediateField K (AlgebraicClosure K)) (z : descentPoint π E) :
    Spec.map (CommRingCat.ofHom E.val.toRingHom) ≫ z.val = y → F ≤ E

def rationalDescent (y : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X)
    (z : Spec (CommRingCat.of K) ⟶ X) (hz : z ≫ π = 𝟙 _)
    (hy : Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ z = y) :
    MinimalDescent π y where
  F := ⊥
  num := NumberField.of_module_finite K _
  finite := inferInstance
  desc := ⟨Spec.map (CommRingCat.ofHom (algebraMap K (⊥ : IntermediateField K (AlgebraicClosure K)))) ≫ z,
    by rw [Category.assoc, hz, Category.comp_id]⟩
  extends_eq := by
    dsimp only
    rw [← Category.assoc, ← Spec.map_comp]
    exact hy
  minimal := fun _ _ _ => bot_le

attribute [local instance] MinimalDescent.num

theorem rationalDiscriminant (y : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X)
    (z : Spec (CommRingCat.of K) ⟶ X) (hz : z ≫ π = 𝟙 _)
    (hy : Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ z = y) :
    let D := rationalDescent π y z hz hy
    Real.log |(NumberField.discr D.F : ℝ)| / Module.finrank ℚ D.F =
      Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K := by
  intro D
  let e : D.F ≃ₐ[ℚ] K := AlgEquiv.ofRingEquiv
    (f := (IntermediateField.botEquiv K (AlgebraicClosure K)).toRingEquiv) (fun q => by exact map_ratCast (IntermediateField.botEquiv K (AlgebraicClosure K)).toRingEquiv q)
  rw [NumberField.discr_eq_discr_of_algEquiv _ e, e.toLinearEquiv.finrank_eq]
  simp

variable {z : Fin u → R} {z' : Fin w → R} (α : K) (x : Fin n → R)
  (P : ChartSystem j z) (Q : ChartSystem j z') (N : ℤ) (out : Cut)

/-- The all-fields inequality for the identity modification and divisor [1].
The valuation data may depend on the descent. -/
def correctAtEveryDescent (m : ℕ) : Prop :=
  ∀ (y : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X),
    y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) →
    y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ exceptionSet j α x out.2 →
    y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ (⊤ : X.IdealSheafData).support →
    ∀ D : MinimalDescent π y, Module.finrank K D.F ≤ 1 →
    (∃! t, t ≫ 𝟙 X = y) ∧
    ∀ t, t ≫ 𝟙 X = y →
    ∃ (W G : Type) (_ : LinearOrderedCommGroupWithZero G),
    ∃ (v : W → Valuation D.F G) (norm : W → ℕ)
      (primitive : W → (Fin m → D.F) → Prop) (coords : (Fin m → D.F) → Prop)
      (allowed : W → Prop),
    P.heightAt t - Q.heightAt t ≤
      (∑ᶠ w, if homogeneousHit (algebraMap K D.F) (v w) [1] (allowed w) coords (primitive w)
        then Real.log (norm w) else 0) / Module.finrank ℚ D.F +
      Real.log |(NumberField.discr D.F : ℝ)| / Module.finrank ℚ D.F +
      ((1/2 : ℚ) : ℝ) * (P.heightAt t - Q.heightAt t) + N

set_option maxHeartbeats 900000 in
theorem solvedEmpty_of_every_descent
    (zero : out.1 = 0) (closed : IsClosed (exceptionSet j α x out.2))
    (proper : exceptionSet j α x out.2 ≠ Set.univ)
    (correct : correctAtEveryDescent π j α x P Q N out m) :
    solvedEmpty π j α x P Q N out m := by
  refine ⟨zero, closed, proper, Empty, NNReal, inferInstance, Empty.elim, Empty.elim,
    fun _ _ => False, fun _ _ => False, ?_⟩
  intro y base outside away point sectionEq extension _
  let D := rationalDescent π y point sectionEq extension
  have degree : Module.finrank K D.F ≤ 1 := le_of_eq IntermediateField.finrank_bot
  obtain ⟨unique,ineq⟩ := correct y base outside away D degree
  refine ⟨unique, ?_⟩
  intro t ht
  obtain ⟨W,G,ord,v,norm,primitive,coords,allowed,bound⟩ := ineq t ht
  let _ := ord
  rw [empty_count, rationalDiscriminant π y point sectionEq extension] at bound
  rw [empty_count]
  exact bound

end
end Q473Plus.Effect.Payload
