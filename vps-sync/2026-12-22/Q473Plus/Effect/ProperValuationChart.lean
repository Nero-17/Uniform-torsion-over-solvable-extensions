import Q473Plus.Effect.AtlasException
import Q473Plus.Effect.ProperLift
import Q473Plus.Effect.RatioValue
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry IsLocalRing
noncomputable section
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K))

set_option backward.isDefEq.respectTransparency false in
theorem generic_scalar (V : X.Opens) [Nonempty V]
    (h : ⊤ ≤ (X.fromSpecStalk (genericPoint X)) ⁻¹ᵁ V) (s : Γ(X,V)) :
    chartScalar (R := X.functionField) (X.fromSpecStalk (genericPoint X)) h s =
      X.germToFunctionField V s := by
  have hv : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›)
  unfold chartScalar Scheme.Hom.appLE Scheme.germToFunctionField
  rw [← ConcreteCategory.comp_apply, Scheme.fromSpecStalk_app hv]
  simp only [Category.assoc]
  have e : (homOfLE (le_top : (X.fromSpecStalk (genericPoint X) ⁻¹ᵁ V) ≤ ⊤)).op ≫ (homOfLE h).op = 𝟙 _ := Subsingleton.elim _ _
  erw [← Category.assoc ((Spec (X.presheaf.stalk (genericPoint X))).presheaf.map (homOfLE (le_top : (X.fromSpecStalk (genericPoint X) ⁻¹ᵁ V) ≤ ⊤)).op), ← Functor.map_comp, e, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
theorem proper_valuation_chart [IsProper π] {ι : Type} (U : ι → X.Opens)
    [∀ a, Nonempty (U a)] (cover : ∀ z : X, ∃ a, z ∈ U a) :
    letI := baseField π
    ∀ O : ValuationSubring X.functionField, (∀ c : K, algebraMap K X.functionField c ∈ O) →
      ∃ a, ∀ y ∈ imageRing π (U a), y ∈ O := by
  let := baseField π
  intro O ho
  obtain ⟨g, hg⟩ := proper_generic_lift π O ho
  obtain ⟨a, ha⟩ := cover (g (closedPoint O))
  have hu : ⊤ ≤ g ⁻¹ᵁ U a := (Scheme.preimage_eq_top_of_closedPoint_mem g ha).ge
  refine ⟨a, ?_⟩
  rintro y ⟨s, rfl⟩
  have ht : ⊤ ≤ (Spec.map (CommRingCat.ofHom (algebraMap O X.functionField)) ≫ g) ⁻¹ᵁ U a :=
    fun z _ => hu (show Spec.map (CommRingCat.ofHom (algebraMap O X.functionField)) z ∈
      (⊤ : (Spec (CommRingCat.of O)).Opens) from trivial)
  have e := scalar_change g hu s (algebraMap O X.functionField) ht
  simp only [hg] at e
  rw [generic_scalar] at e
  change X.germToFunctionField (U a) s ∈ O
  rw [← e]
  exact (chartScalar g hu s).property
end
end Q473Plus.Effect.Payload
