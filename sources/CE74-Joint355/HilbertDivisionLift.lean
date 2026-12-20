import HilbertEtalePrincipal
import Mathlib.AlgebraicGeometry.Sites.Etale

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
theorem hilbert_division_lift {A S : Scheme.{0}} [IsIntegral A]
    (h : A ⟶ S) (m : A ⟶ A) [Etale m] [IsFinite m] (hm : m ≫ h = h)
    (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S) :
    Function.Surjective (hilbertFibreMul h m hm b) := by
  have hc : IsClopen (Set.range m) :=
    ⟨m.isClosedMap.isClosed_range,m.isOpenMap.isOpen_range⟩
  have surj : Function.Surjective m := Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty _))
  have lift (f : Spec (.of L) ⟶ A) : ∃ g : Spec (.of L) ⟶ A, g ≫ m = f := by
    obtain ⟨⟨x,a⟩,rfl⟩ := (Scheme.SpecToEquivOfField L A).symm.surjective f
    obtain ⟨y,rfl⟩ := surj x
    algebraize [(m.residueFieldMap y).hom, a.hom]
    let v : A.residueField y →ₐ[A.residueField (m y)] L := IsSepClosed.lift
    have fac : m.residueFieldMap y ≫ CommRingCat.ofHom v.toRingHom = a := by
      ext1
      exact v.comp_algebraMap
    refine ⟨Spec.map (CommRingCat.ofHom v.toRingHom) ≫ A.fromSpecResidueField y,?_⟩
    simp [Scheme.SpecToEquivOfField, ← fac]
  intro x
  obtain ⟨y,hy⟩ := lift x.val
  have yb : y ≫ h = b := by rw [← hm, ← Category.assoc, hy, x.property]
  exact ⟨⟨y,yb⟩,Subtype.ext hy⟩

end Q473Plus.Effect.Payload
