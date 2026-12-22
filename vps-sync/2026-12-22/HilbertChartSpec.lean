import HilbertAffineEquiv

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {T X : Scheme.{0}}

/-- The algebra structure is obtained from this very chart's structural map. -/
theorem hilbert_chart_spec (t : T ⟶ Spec (.of K)) [IsAffine T] [LocallyOfFiniteType t] :
    ∃ A : CommRingCat.{0}, ∃ a : Algebra K A, letI := a;
      Algebra.FiniteType K A ∧ ∃ g : T ≅ Spec A,
        g.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = t := by
  let e := T.isoSpec
  let f : K →+* Γ(T,⊤) := (Spec.preimage (e.inv ≫ t)).hom
  have eq : Spec.map (CommRingCat.ofHom f) = e.inv ≫ t := Spec.map_preimage _
  have ft : f.FiniteType := by
    change (CommRingCat.ofHom f).hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    rw [eq]
    infer_instance
  letI := f.toAlgebra
  have fin : Algebra.FiniteType K Γ(T,⊤) := RingHom.finiteType_algebraMap.mp ft
  refine ⟨Γ(T,⊤), f.toAlgebra, fin, e, ?_⟩
  change e.hom ≫ Spec.map (CommRingCat.ofHom f) = t
  rw [eq, Iso.hom_inv_id_assoc]

theorem hilbert_cover_spec (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    [LocallyOfFiniteType p] [∀ i, IsAffine (U.X i)] (i : U.I₀) :
    ∃ A : CommRingCat.{0}, ∃ a : Algebra K A, letI := a;
      Algebra.FiniteType K A ∧ ∃ g : U.X i ≅ Spec A,
        g.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) = U.f i ≫ p :=
  hilbert_chart_spec (U.f i ≫ p)

end Q473Plus.Effect.Payload
