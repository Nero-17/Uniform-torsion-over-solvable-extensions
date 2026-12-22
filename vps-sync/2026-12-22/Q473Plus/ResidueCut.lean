import Q473Plus.RestrictedOrbit
open AlgebraicGeometry CategoryTheory
namespace Q473Plus
variable {G X Y k : Type} [Group G] [MulAction G X] [Field k]
variable {E : Type} [Field E] {S U V : Scheme}
local notation "Ω" => Spec (CommRingCat.of k)

theorem residue_cut {q : X → Y} (j : E →+* k)
    (x : Spec (CommRingCat.of E) ⟶ S) (π : U ⟶ V) (t : V ⟶ S)
    [MulAction G (Ω ⟶ U)] (cover : SpecOrbitCover G k (fun z : Ω ⟶ U => z ≫ π))
    (a : X ≃ {z : Ω ⟶ U // z ≫ π ≫ t = Spec.map (CommRingCat.ofHom j) ≫ x})
    (b : Y ≃ {z : Ω ⟶ V // z ≫ t = Spec.map (CommRingCat.ofHom j) ≫ x})
    (square : ∀ z, (a z).val ≫ π = (b (q z)).val)
    (move : ∀ (g : G) z, (a (g • z)).val = g • (a z).val) : RestrictedOrbit G k q := by
  let i : X ↪ (Ω ⟶ U) := ⟨fun z => (a z).val,fun _ _ h => a.injective (Subtype.ext h)⟩
  let l : Y ↪ (Ω ⟶ V) := ⟨fun z => (b z).val,fun _ _ h => b.injective (Subtype.ext h)⟩
  refine ⟨_,_,_,_,i,l,cover,square,move,?_⟩
  intro u y e
  change u ≫ π = (b y).val at e
  have hu : u ≫ π ≫ t = Spec.map (CommRingCat.ofHom j) ≫ x := by
    rw [← Category.assoc,e]
    exact (b y).property
  exact ⟨a.symm ⟨u,hu⟩,congrArg Subtype.val (a.apply_symm_apply _)⟩

noncomputable def residue_points {W : Scheme}
    (j : E →+* k) (x : Spec (CommRingCat.of E) ⟶ S) (t : V ⟶ S)
    (f : W ⟶ V) (p : W ⟶ Spec (CommRingCat.of E))
    (h : IsPullback f p t x) :
    {z : Ω ⟶ W // z ≫ p = Spec.map (CommRingCat.ofHom j)} ≃
    {z : Ω ⟶ V // z ≫ t = Spec.map (CommRingCat.ofHom j) ≫ x} where
  toFun z := ⟨z.val ≫ f, by rw [Category.assoc,h.w,← Category.assoc,z.property]⟩
  invFun z := ⟨h.lift z.val _ z.property, h.lift_snd _ _ _⟩
  left_inv z := by
    apply Subtype.ext
    apply h.hom_ext
    · exact h.lift_fst _ _ _
    · exact (h.lift_snd _ _ _).trans z.property.symm
  right_inv z := Subtype.ext (h.lift_fst _ _ _)
end Q473Plus
