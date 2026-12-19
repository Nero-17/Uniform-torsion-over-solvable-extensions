import Q473.PolarBridge.GaloisMatrix

/-! Restriction of a Galois-equivariant geometric Rosati involution. -/

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge

variable {K : Type} [Field K] (X : AbelianVariety K)

theorem conjEntry_fixed (F : IntermediateField K (AlgebraicClosure K))
    (τ : ↥F.fixingSubgroup) (a : ↥(fixedEndRing X F)) :
    conjEntry X (fixingElement F τ) (includeMap X F a) = includeMap X F a := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  let s := fixingElement F τ
  have h := (conjEntry_apply X s (includeMap X F a) (s⁻¹ • x)).trans
    (a.property.2 τ.val τ.property (s⁻¹ • x)).symm
  change (conjEntry X s (includeMap X F a)).val (s • (s⁻¹ • x)) = a.val (s • (s⁻¹ • x)) at h
  change (conjEntry X s (includeMap X F a)).val x = a.val x
  rwa [smul_inv_smul] at h

variable [StarRing ↥(geometricEndRing X)]
    (hstar : ∀ (τ : Field.absoluteGaloisGroup K) r,
      conjEntry X τ (star r) = star (conjEntry X τ r))
    (F : IntermediateField K (AlgebraicClosure K))

private def rosatiEntry (x : ↥(fixedEndRing X F)) : ↥(fixedEndRing X F) := by
  refine ⟨(star (includeMap X F x)).val, (star (includeMap X F x)).property, ?_⟩
  intro σ hσ y
  have h := conjEntry_apply X (fixingElement F ⟨σ, hσ⟩) (star (includeMap X F x)) y
  rw [hstar, conjEntry_fixed] at h
  exact h

@[instance_reducible] def fixedRosati : StarRing ↥(fixedEndRing X F) where
  star := rosatiEntry X hstar F
  star_involutive := by
    intro x
    apply Subtype.ext
    exact congrArg (fun a : ↥(geometricEndRing X) => a.val) (star_star (includeMap X F x))
  star_mul := by
    intro x y
    apply Subtype.ext
    exact congrArg (fun a : ↥(geometricEndRing X) => a.val)
      (star_mul (includeMap X F x) (includeMap X F y))
  star_add := by
    intro x y
    apply Subtype.ext
    exact congrArg (fun a : ↥(geometricEndRing X) => a.val)
      (star_add (includeMap X F x) (includeMap X F y))

theorem fixedRosati_apply :
    letI := fixedRosati X hstar F
    ∀ x, includeMap X F (star x) = star (includeMap X F x) :=
  fun _ => rfl

end Q473.PolarBridge
end
