import Q473Plus.Effect.EtaleTransitions
import Mathlib.AlgebraicGeometry.Morphisms.Etale
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Module KaehlerDifferential
noncomputable section
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) {V W : X.Opens}

theorem affine_etale_restriction [Nonempty V] [Nonempty W]
    (av : IsAffineOpen V) (aw : IsAffineOpen W) (g : W ≤ V) :
    letI := (baseRing π V).toAlgebra
    letI := (baseRing π W).toAlgebra
    etaleRestriction K Γ(X,V) Γ(X,W) X.functionField := by
  let _ := (baseRing π V).toAlgebra
  let _ := (baseRing π W).toAlgebra
  let f := (X.presheaf.map (homOfLE g).op).hom
  let _ := f.toAlgebra
  have hf := Scheme.Hom.etale_appLE (𝟙 X) av aw g
  unfold Scheme.Hom.appLE at hf
  simp only [Scheme.Hom.id_app] at hf
  have et : Algebra.Etale Γ(X,V) Γ(X,W) := hf
  refine ⟨f.toAlgebra,IsScalarTower.of_algebraMap_eq fun a => ?_,
    IsScalarTower.of_algebraMap_eq fun a => ?_,inferInstance⟩
  · change baseRing π W a = f (baseRing π V a)
    unfold baseRing f
    simp only [CommRingCat.hom_comp,RingHom.comp_apply]
    conv_rhs => rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  · exact (ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE g) (genericPoint X)
      (((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr
        (by simpa using (show Nonempty W from inferInstance)))) a).symm
theorem affine_base_tower [Nonempty V] :
    letI := baseField π
    letI := (baseRing π V).toAlgebra
    IsScalarTower K Γ(X,V) X.functionField :=
  letI := baseField π
  letI := (baseRing π V).toAlgebra
  IsScalarTower.of_algebraMap_eq fun a => (base_germ π V a).symm

theorem affine_meet_nonempty [Nonempty V] [Nonempty W] : Nonempty (V ⊓ W : X.Opens) :=
  ⟨⟨genericPoint X,
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
      (by simpa using (show Nonempty V from inferInstance)),
    ((genericPoint_spec X).mem_open_set_iff W.isOpen).mpr
      (by simpa using (show Nonempty W from inferInstance))⟩⟩

theorem affine_differential_transitions {J : Type} (U : J → X.Opens) [∀ i, Nonempty (U i)]
    (av : ∀ i, IsAffineOpen (U i)) (aw : ∀ i j, IsAffineOpen (U i ⊓ U j)) (n : ℕ) :
    letI := baseField π
    letI : ∀ i, Algebra K Γ(X,U i) := fun i => (baseRing π (U i)).toAlgebra
    letI : ∀ i, IsScalarTower K Γ(X,U i) X.functionField := fun i => affine_base_tower π
    letI : ∀ i, IsFractionRing Γ(X,U i) X.functionField :=
      fun i => functionField_isFractionRing_of_isAffineOpen X _ (av i)
    letI : ∀ i j, Nonempty (U i ⊓ U j : X.Opens) := fun _ _ => affine_meet_nonempty
    ∀ (b : ∀ i, Basis (Fin n) Γ(X,U i) (KaehlerDifferential K Γ(X,U i)))
      (x : ∀ i, Fin n → Γ(X,U i)), (∀ i k, b i k = D K Γ(X,U i) (x i k)) →
      ∃ a : Transitions U, ∀ i j, X.germToFunctionField (U i ⊓ U j) (a.val i j) =
        (overlapBasis X.functionField (nonZeroDivisors Γ(X,U j)) (b j)).det
          (overlapBasis X.functionField (nonZeroDivisors Γ(X,U i)) (b i)) := by
  let _ := baseField π
  let _ : ∀ i, Algebra K Γ(X,U i) := fun i => (baseRing π (U i)).toAlgebra
  have : ∀ i, IsScalarTower K Γ(X,U i) X.functionField := fun i => affine_base_tower π
  have : ∀ i, IsFractionRing Γ(X,U i) X.functionField :=
    fun i => functionField_isFractionRing_of_isAffineOpen X _ (av i)
  have : ∀ i j, Nonempty (U i ⊓ U j : X.Opens) := fun _ _ => affine_meet_nonempty
  intro b x h
  have hp (i : J) : genericPoint X ∈ U i :=
    ((genericPoint_spec X).mem_open_set_iff (U i).isOpen).mpr
      (by simpa using (show Nonempty (U i) from inferInstance))
  refine etale_transitions U (genericPoint X) hp (RingEquiv.refl X.functionField)
    (fun i => Γ(X,U i)) b x h ?_
  intro i j
  exact ⟨(baseRing π _).toAlgebra, affine_base_tower π,
    functionField_isFractionRing_of_isAffineOpen X _ (aw i j),
    affine_etale_restriction π (av i) (aw i j) inf_le_left,
    affine_etale_restriction π (av j) (aw i j) inf_le_right⟩
end
end Q473Plus.Effect.Payload
