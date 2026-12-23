import Mathlib

namespace Q473.CE74

theorem dmap2842 {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] (f : A →ₐ[k] B) :
    ∃ F : KaehlerDifferential k A →ₛₗ[f.toRingHom] KaehlerDifferential k B,
      ∀ a : A, F (KaehlerDifferential.D k A a) = KaehlerDifferential.D k B (f a) := by
  letI : Algebra A B := f.toAlgebra
  letI : IsScalarTower k A B :=
    IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  let L := KaehlerDifferential.map k k A B
  let F : KaehlerDifferential k A →ₛₗ[f.toRingHom] KaehlerDifferential k B :=
    { toFun := L
      map_add' := fun x y => L.map_add x y
      map_smul' := by
        intro a x
        change L (a • x) = algebraMap A B a • L x
        rw [L.map_smul, IsScalarTower.algebraMap_smul B] }
  exact ⟨F, fun a => KaehlerDifferential.map_D k k A B a⟩

end Q473.CE74

#print axioms Q473.CE74.dmap2842
