import Mathlib
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.Degree
theorem degree_point_base {I J K : Type} [Field K] (a : I → K) (z : J → K) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval (Sum.elim a z) (R := K)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.rename (Sum.inl : I → I ⊕ J) (R := K)).toRingHom) =
    Spec.map (CommRingCat.ofHom (MvPolynomial.aeval a (R := K)).toRingHom) := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  change ((MvPolynomial.aeval (Sum.elim a z) (R := K)).comp
    (MvPolynomial.rename (Sum.inl : I → I ⊕ J))).toRingHom = _
  have he : (MvPolynomial.aeval (Sum.elim a z) (R := K)).comp
      (MvPolynomial.rename (Sum.inl : I → I ⊕ J)) = MvPolynomial.aeval a := by
    ext i
    simp
  rw [he]
  rfl
end Q473Plus.Effect.Degree
