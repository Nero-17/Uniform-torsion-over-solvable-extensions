import Q473Plus.SpecOrbitCover
open CategoryTheory AlgebraicGeometry
namespace Q473Plus
section
variable {G : Type*} [Group G] {C : Type*} [Category C] {Ω U V S : C}
    [MulAction G (Ω ⟶ U)] (π : U ⟶ V) (t : V ⟶ S) (b : Ω ⟶ S)
    (inv : ∀ (g : G) (z : Ω ⟶ U), (g • z) ≫ π = z ≫ π)

@[instance_reducible] def upperAction : MulAction G {z : Ω ⟶ U // z ≫ π ≫ t = b} where
  smul g z := ⟨g • z.val, by rw [← Category.assoc, inv, Category.assoc, z.property]⟩
  one_smul z := Subtype.ext (one_smul G z.val)
  mul_smul g h z := Subtype.ext (mul_smul g h z.val)

theorem upperAction_val (g : G) (z : {z : Ω ⟶ U // z ≫ π ≫ t = b}) :
    letI := upperAction π t b inv
    (g • z).val = g • z.val := rfl
end

section
variable {G k : Type} [Group G] [Finite G] [Field k] [Algebra ℚ k] [IsAlgClosed k]
    {U V S : Scheme.{0}} [MulAction G (Spec (CommRingCat.of k) ⟶ U)]
    {π : U ⟶ V} (t : V ⟶ S) (b : Spec (CommRingCat.of k) ⟶ S)
    (cover : SpecOrbitCover G k (fun z : Spec (CommRingCat.of k) ⟶ U => z ≫ π))

include cover in
theorem SpecOrbitCover.projection_invariant (g : G) (z : Spec (CommRingCat.of k) ⟶ U) :
    (g • z) ≫ π = z ≫ π :=
  ((cover.affine.orbit.2 z (g • z)).mpr ⟨g,rfl⟩).symm

@[instance_reducible] noncomputable def SpecOrbitCover.upperAction :
    MulAction G {z : Spec (CommRingCat.of k) ⟶ U // z ≫ π ≫ t = b} :=
  Q473Plus.upperAction π t b cover.projection_invariant

theorem SpecOrbitCover.upperAction_val (g : G)
    (z : {z : Spec (CommRingCat.of k) ⟶ U // z ≫ π ≫ t = b}) :
    letI := cover.upperAction t b
    (g • z).val = g • z.val := rfl
end
end Q473Plus
