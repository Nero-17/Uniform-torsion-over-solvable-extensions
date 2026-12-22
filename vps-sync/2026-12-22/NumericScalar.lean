import NumericGraph
import Q473Plus.Effect.RatioValue
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {I R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X]
  (g : X ⟶ projective I) (x : Spec (CommRingCat.of R) ⟶ X)

theorem numericScalarRatio (i : I) (j k : live g) (hj : ⊤ ≤ x ⁻¹ᵁ projectiveOpen g j)
    (hk : ⊤ ≤ x ⁻¹ᵁ projectiveOpen g k) :
    chartScalar x hk (allRatio g j.val k) * chartScalar x hj (allRatio g i j) =
      chartScalar x hk (allRatio g i k) := by
  let V := projectiveOpen g j ⊓ projectiveOpen g k
  have hv : ⊤ ≤ x ⁻¹ᵁ V := fun z hz => ⟨hj hz,hk hz⟩
  let v := x.appLE V ⊤ hv ≫ (Scheme.ΓSpecIso (.of R)).hom
  have h := congrArg v (all_ratio_mul g i j k)
  rw [map_mul] at h
  change chartScalar x hv _ * chartScalar x hv _ = chartScalar x hv _ at h
  rw [scalar_res x _ hv hj,scalar_res x _ hv hk,scalar_res x _ hv hk,mul_comm] at h
  exact h

theorem numericSpecScalar {V : X.Opens} (hv : IsAffineOpen V) (a : Γ(X,V)) :
    chartScalar hv.fromSpec hv.fromSpec_preimage_self.ge a = a := by
  have q : hv.fromSpec.appLE V ⊤ hv.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(X,V)).inv := by
    rw [Scheme.Hom.appLE,hv.fromSpec_app_self,Category.assoc,← Functor.map_comp,
      Subsingleton.elim (_ ≫ _) (𝟙 _),(Spec Γ(X,V)).presheaf.map_id,Category.comp_id]
  unfold chartScalar
  rw [q, ← ConcreteCategory.comp_apply, Iso.inv_hom_id]
  rfl
end Q473Plus.Effect.Payload
