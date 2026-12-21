import Mathlib
namespace Q473Plus.Lie.Grid.Model
open CategoryTheory AlgebraicGeometry
variable {F A : Type} [Group F] [CommRing A]

def markingInvariant95 (δ : F →* (A ≃+* A)) : Subring (F → A) where
  carrier := {f | ∀ x u : F, f (x * u) = δ (u⁻¹) (f x)}
  zero_mem' := fun _ u => (map_zero (δ (u⁻¹))).symm
  one_mem' := fun _ u => (map_one (δ (u⁻¹))).symm
  add_mem' := by
    intro f g hf hg x u
    change f (x*u) + g (x*u) = δ (u⁻¹) (f x + g x)
    rw [hf x u,hg x u,map_add]
  mul_mem' := by
    intro f g hf hg x u
    change f (x*u) * g (x*u) = δ (u⁻¹) (f x * g x)
    rw [hf x u,hg x u,map_mul]
  neg_mem' := by
    intro f hf x u
    change -f (x*u) = δ (u⁻¹) (-f x)
    rw [hf x u,map_neg]

def markingRingEquiv95 (δ : F →* (A ≃+* A)) : ↥(markingInvariant95 δ) ≃+* A where
  toFun f := f.val 1
  invFun a := ⟨fun x => δ (x⁻¹) a, by
    intro x u
    change δ ((x*u)⁻¹) a = δ (u⁻¹) (δ (x⁻¹) a)
    rw [mul_inv_rev,map_mul]
    rfl⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change δ (x⁻¹) (f.val 1) = f.val x
    simpa only [one_mul] using (f.property 1 x).symm
  right_inv a := by
    change δ ((1 : F)⁻¹) a = a
    rw [inv_one,map_one]
    rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def markingRingIso95 (δ : F →* (A ≃+* A)) :
    CommRingCat.of ↥(markingInvariant95 δ) ≅ CommRingCat.of A where
  hom := CommRingCat.ofHom (markingRingEquiv95 δ).toRingHom
  inv := CommRingCat.ofHom (markingRingEquiv95 δ).symm.toRingHom
  hom_inv_id := by
    ext f x
    exact congrArg (fun z : ↥(markingInvariant95 δ) => z.val x)
      ((markingRingEquiv95 δ).symm_apply_apply f)
  inv_hom_id := by
    ext a
    exact (markingRingEquiv95 δ).apply_symm_apply a

noncomputable def markingSpecIso95 (δ : F →* (A ≃+* A)) :
    Spec (CommRingCat.of ↥(markingInvariant95 δ)) ≅ Spec (CommRingCat.of A) where
  hom := Spec.map (markingRingIso95 δ).inv
  inv := Spec.map (markingRingIso95 δ).hom
  hom_inv_id := by rw [← Spec.map_comp,Iso.hom_inv_id,Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp,Iso.inv_hom_id,Spec.map_id]

#print axioms markingSpecIso95
end Q473Plus.Lie.Grid.Model
