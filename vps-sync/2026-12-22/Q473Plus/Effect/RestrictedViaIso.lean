import Q473Plus.Effect.RestrictedFromField
import Q473Plus.Effect.BranchLabels
namespace Q473Plus.Effect.Payload.GeometricFamily
open AlgebraicGeometry CategoryTheory PrimeSpectrum Topology
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {X : Scheme.{0}}
theorem restricted_via_iso (e : X ≅ Spec (CommRingCat.of B)) (q : X ⟶ Spec (CommRingCat.of A))
    (eq : q = e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) (a : A) (s : B)
    {n : WithBot ENat}
    (bound : ∀ p ∈ basicOpen a,
      topologicalKrullDim ↥((@Subtype.val _ (fun x => x ∈ comap (algebraMap A B) ⁻¹' {p})) ⁻¹'
        (basicOpen s : Set (PrimeSpectrum B))ᶜ) < n) :
    ∀ p ∈ basicOpen a, topologicalKrullDim
      ↥(Subtype.val ⁻¹' (e.hom ⁻¹ᵁ basicOpen s : Set X)ᶜ : Set ↥(q ⁻¹' {p})) < n := by
  intro p hp
  let D : Set ↥(q ⁻¹' {p}) := Subtype.val ⁻¹' (e.hom ⁻¹ᵁ basicOpen s : Set X)ᶜ
  let T : Set ↥(comap (algebraMap A B) ⁻¹' {p}) :=
    Subtype.val ⁻¹' (basicOpen s : Set (PrimeSpectrum B))ᶜ
  let f : D → T := fun x => ⟨⟨e.hom x.val.val,by
    have hx : q x.val.val = p := x.val.property
    exact (congrArg (fun z : X ⟶ Spec (CommRingCat.of A) => z x.val.val) eq.symm).trans hx⟩,x.property⟩
  have emb : IsInducing f := by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    apply IsInducing.subtypeVal.of_comp_iff.mp
    exact e.hom.homeomorph.isInducing.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
  exact lt_of_le_of_lt emb.topologicalKrullDim_le (bound p hp)
#print axioms restricted_via_iso
theorem branch_hit_dim {k : Type} [Field k] (F : GeometricFamily k)
    (e : F.X ≅ Spec (CommRingCat.of B)) (q : F.X ⟶ Spec (CommRingCat.of A))
    (r : Spec (CommRingCat.of A) ⟶ F.B)
    (eq : q = e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A B))) (a : A) (s : B)
    {n : ℕ}
    (bound : ∀ p ∈ basicOpen a,
      topologicalKrullDim ↥((@Subtype.val _ (fun x => x ∈ comap (algebraMap A B) ⁻¹' {p})) ⁻¹'
        (basicOpen s : Set (PrimeSpectrum B))ᶜ) < n) :
    let G := F.overBranches q r
    let U : G.X.Opens := e.hom ⁻¹ᵁ basicOpen s
    let V : G.B.Opens := basicOpen a
    let H := G.overHitComplement (U ⊓ G.π ⁻¹ᵁ V) V
    ∀ b : H.B, topologicalKrullDim ↥(H.π ⁻¹' {b}) < n :=
  hit_dim_from_restricted (F.overBranches q r) (e.hom ⁻¹ᵁ basicOpen s) (basicOpen a)
    (restricted_via_iso e q eq a s bound)
#print axioms branch_hit_dim
end Q473Plus.Effect.Payload.GeometricFamily
