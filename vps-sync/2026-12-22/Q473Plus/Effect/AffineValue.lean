import Q473Plus.Effect.FibreCoordinates
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K R L : Type} [Field K] [CommRing R] [Field L]
  [Algebra K R] [Algebra K L] (j : Spec (CommRingCat.of R) ⟶ X) {U : X.Opens}
  (hj : ⊤ ≤ j ⁻¹ᵁ U) (v : R →ₐ[K] L)

def chartScalar (r : Γ(X,U)) : R :=
  (Scheme.ΓSpecIso (.of R)).hom (j.appLE U ⊤ hj r)

theorem in_chart (hj : ⊤ ≤ j ⁻¹ᵁ U) : ⊤ ≤ (chartPoint j v) ⁻¹ᵁ U :=
  fun t _ => hj (show (Spec.map (CommRingCat.ofHom v.toRingHom)) t ∈
    (⊤ : (Spec (CommRingCat.of R)).Opens) from trivial)

theorem affine_value (hj : ⊤ ≤ j ⁻¹ᵁ U) (r : Γ(X,U)) :
    scalarValue (chartPoint j v) r (in_chart j v hj) = v (chartScalar j hj r) := by
  let f := CommRingCat.ofHom v.toRingHom
  have e := Scheme.Hom.appLE_comp_appLE (Spec.map f) j U ⊤ ⊤ hj le_rfl
  have a : (Spec.map f).appLE ⊤ ⊤ le_rfl = (Spec.map f).appTop :=
    (Spec.map f).appLE_eq_app
  rw [a] at e
  have eq := congrArg (fun k => k ≫ (Scheme.ΓSpecIso (.of L)).hom) e
  rw [Category.assoc,Scheme.ΓSpecIso_naturality] at eq
  exact ConcreteCategory.congr_hom eq.symm r
end
end Q473Plus.Effect.Payload
