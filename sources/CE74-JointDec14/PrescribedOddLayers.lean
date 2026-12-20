import Q473Plus.Surface.PrescribedOdd
import Q473Plus.Layers

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge

theorem prescribed_odd_layers {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (C : ∀ (l : ℕ) [Fact l.Prime], LayerCoordinates l (Fin 4) A.Points)
    (polar : ∀ (l : ℕ) [Fact l.Prime],
      (LayerCoordinates.representation (Gal K) (C l)).range ≤ standardFour ℤ_[l])
    (image : (fourRepresentation A C polar).range.index = 2)
    (s : Finset ℕ) (odd : ∀ p ∈ s, p.Prime ∧ Odd p)
    (U : ∀ p, Subgroup (fourFactor p)) (op : ∀ p ∈ s, IsOpen (U p : Set (fourFactor p)))
    (pro : ∀ p ∈ s, ProPrimeTower p (U p)) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      (∀ p ∈ s, E.fixingSubgroup.map ((Pi.evalMonoidHom fourFactor p).comp
        (adelicFourDual.toMonoidHom.comp (fourRepresentation A C polar))) = U p) ∧
      ∃ (_ : NumberField ↥E) (B : PullbackModel A (baseSpecMap E)),
        ∀ (h l : ℕ) [Fact l.Prime], l ∉ s →
          ∀ x : torsionOver B.variety (solvableLayer ↥E h), l • x = 0 → x = 0 := by
  obtain ⟨E,fin,images,away⟩ := prescribed_odd_places A C polar image s odd U op pro
  letI : NumberField ↥E := NumberField.of_module_finite K E
  obtain ⟨B⟩ := exists_pullback_model A (baseSpecMap E)
  refine ⟨E,fin,images,inferInstance,B,?_⟩
  intro h l hl out x hx
  let f := (layers B.variety h).subtype.comp (layerEquiv B.variety h).symm.toAddMonoidHom
  have inj : Function.Injective f :=
    Subtype.val_injective.comp (layerEquiv B.variety h).symm.injective
  apply inj
  rw [map_zero]
  exact away B l out (f x) (by rw [← map_nsmul, hx, map_zero])

end Q473Plus.Surface
