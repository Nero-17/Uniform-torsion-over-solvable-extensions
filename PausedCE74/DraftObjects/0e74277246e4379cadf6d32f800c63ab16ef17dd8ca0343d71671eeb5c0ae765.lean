import Legendre473TranslateInfinity
import Legendre473ActualSumLocal

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry SumOverlap
open scoped TensorProduct
variable {R A : Type} [CommRing R] [Algebra ℚ R] [CommRing A]

def translatedPairHom (u v w z : R)
    (h : v^2 = u*(1-u)*(1-3*u)) (k : z^2 = w*(1-w)*(1-3*w)) :
    sumPairRing →ₐ[ℚ] R :=
  Algebra.TensorProduct.lift (translateInfinityEval u v h)
    (translateInfinityEval w z k) (fun _ _ => Commute.all _ _)

theorem translatedPairHom_left (u v w z : R)
    (h : v^2 = u*(1-u)*(1-3*u)) (k : z^2 = w*(1-w)*(1-3*w)) :
    (translatedPairHom u v w z h k).comp sumPairLeft = translateInfinityEval u v h := by
  apply AlgHom.ext
  intro x
  simp [translatedPairHom, sumPairLeft]

theorem translatedPairHom_right (u v w z : R)
    (h : v^2 = u*(1-u)*(1-3*u)) (k : z^2 = w*(1-w)*(1-3*w)) :
    (translatedPairHom u v w z h k).comp sumPairRight = translateInfinityEval w z k := by
  apply AlgHom.ext
  intro x
  simp [translatedPairHom, sumPairRight]

private def pairRingHom473 (i : Chart false →ₐ[ℚ] sumPairRing) :
    CommRingCat.of (Chart false) ⟶ CommRingCat.of sumPairRing :=
  CommRingCat.ofHom i.toRingHom

theorem translatedPairProjections (j : R →+* A) (u v w z : R)
    (h : v^2 = u*(1-u)*(1-3*u)) (k : z^2 = w*(1-w)*(1-3*w)) :
    let f := Spec.map (CommRingCat.ofHom
      (j.comp (translatedPairHom u v w z h k).toRingHom))
    (f ≫ Spec.map (pairRingHom473 sumPairLeft) ≫ legendreInl =
      Spec.map (CommRingCat.ofHom j) ≫ translateInfinityMorphism u v h) ∧
    (f ≫ Spec.map (pairRingHom473 sumPairRight) ≫ legendreInl =
      Spec.map (CommRingCat.ofHom j) ≫ translateInfinityMorphism w z k) := by
  have proj (i : Chart false →ₐ[ℚ] sumPairRing)
      (g : Chart false →ₐ[ℚ] R)
      (hi : (translatedPairHom u v w z h k).comp i = g) :
      Spec.map (CommRingCat.ofHom
        (j.comp (translatedPairHom u v w z h k).toRingHom)) ≫
        Spec.map (CommRingCat.ofHom i.toRingHom) ≫ legendreInl =
      Spec.map (CommRingCat.ofHom j) ≫
        Spec.map (CommRingCat.ofHom g.toRingHom) ≫ legendreInl := by
    subst g
    rw [← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp] <;> rfl
  exact ⟨proj _ _ (translatedPairHom_left u v w z h k),
    proj _ _ (translatedPairHom_right u v w z h k)⟩
end Q473.Legendre473
