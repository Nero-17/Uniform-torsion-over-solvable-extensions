import Q473Plus.Effect.ImageRing
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} {V : X.Opens} (hv : IsAffineOpen V)
  {R : Type} [CommRing R] (b : Γ(X,V) ≃+* R)

def rechart := Spec.map (CommRingCat.ofHom b.toRingHom) ≫ hv.fromSpec

instance rechart_open : IsOpenImmersion (rechart hv b) := by
  have : IsIso (CommRingCat.ofHom b.toRingHom) :=
    ⟨CommRingCat.ofHom b.symm.toRingHom,by ext; simp,by ext; simp⟩
  unfold rechart
  infer_instance

theorem rechart_range : rechart hv b ''ᵁ ⊤ = V := by
  have : IsIso (CommRingCat.ofHom b.toRingHom) :=
    ⟨CommRingCat.ofHom b.symm.toRingHom,by ext; simp,by ext; simp⟩
  unfold rechart
  erw [Scheme.Hom.image_top_eq_opensRange,Scheme.Hom.opensRange_comp_of_isIso,
    hv.opensRange_fromSpec]

theorem rechart_app (g : ⊤ ≤ rechart hv b ⁻¹ᵁ V) :
    (rechart hv b).appLE V ⊤ g ≫ (Scheme.ΓSpecIso (.of R)).hom =
      CommRingCat.ofHom b.toRingHom := by
  let m := Spec.map (CommRingCat.ofHom b.toRingHom)
  have q : hv.fromSpec.appLE V ⊤ hv.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(X,V)).inv := by
    rw [Scheme.Hom.appLE,hv.fromSpec_app_self,Category.assoc,← Functor.map_comp,
      Subsingleton.elim (_ ≫ _) (𝟙 _),(Spec Γ(X,V)).presheaf.map_id,Category.comp_id]
  have eq := Scheme.Hom.appLE_comp_appLE m hv.fromSpec V ⊤ ⊤ hv.fromSpec_preimage_self.ge le_rfl
  have w : m.appLE ⊤ ⊤ le_rfl = m.appTop := m.appLE_eq_app
  rw [q,w] at eq
  rw [show (rechart hv b).appLE V ⊤ g = _ from eq.symm,Category.assoc]
  unfold m
  erw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
end
end Q473Plus.Effect.Payload
