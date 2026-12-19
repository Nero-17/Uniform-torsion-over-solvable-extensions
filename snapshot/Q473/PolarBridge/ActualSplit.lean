import Q473.ModelBridge.Actual
import Q473.PolarBridge.Unpolarized

/-! A split pair of geometric morphisms realizes the corner in the actual
endomorphism ring fixed over the given intermediate field. -/

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K]

/-- Additive natural transformations on test schemes over the geometric point. -/
structure ActualHomFamily (B X : AbelianVariety K) where
  app : ∀ (T : Over (Spec (.of K))), (T ⟶ geometricSpec K) → (B.sections T →+ X.sections T)
  natural : ∀ {S T : Over (Spec (.of K))} (v : S ⟶ T) (t : T ⟶ geometricSpec K)
    (x : B.sections T), app S (v ≫ t) (B.restrict v x) = X.restrict v (app T t x)

def ActualGeometricHom (B X : AbelianVariety K) (j : B.Points →+ X.Points) : Prop :=
  ∃ J : ActualHomFamily B X, J.app (geometricSpec K) (𝟙 _) = j

def ActualEquivariant (B X : AbelianVariety K)
    (F : IntermediateField K (AlgebraicClosure K)) (j : B.Points →+ X.Points) : Prop :=
  ∀ σ ∈ F.fixingSubgroup, ∀ x : B.Points,
    j ((show Field.absoluteGaloisGroup K from σ) • x) =
      (show Field.absoluteGaloisGroup K from σ) • j x

/-- The inclusion and projection are given at the geometric point, with
their naturality and field of definition specified separately. -/
structure ActualSplit (B X : AbelianVariety K) (F : IntermediateField K (AlgebraicClosure K)) where
  j : B.Points →+ X.Points
  p : X.Points →+ B.Points
  retract : ∀ x, p (j x) = x
  geometric_j : ActualGeometricHom B X j
  geometric_p : ActualGeometricHom X B p
  equivariant_j : ActualEquivariant B X F j
  equivariant_p : ActualEquivariant X B F p

variable {B X : AbelianVariety K} {F : IntermediateField K (AlgebraicClosure K)}

/-- Composing on both sides preserves representability on the geometric
base and equivariance under the full fixing subgroup. -/
private def fixedComposite (j : B.Points →+ X.Points) (p : X.Points →+ B.Points)
    (hj : ActualGeometricHom B X j) (hp : ActualGeometricHom X B p)
    (ej : ActualEquivariant B X F j) (ep : ActualEquivariant X B F p)
    (a : ↥(fixedEndRing B F)) : ↥(fixedEndRing X F) := by
  refine ⟨j.comp (a.val.comp p), ?_, ?_⟩
  · obtain ⟨J, hJ⟩ := hj
    obtain ⟨P, hP⟩ := hp
    have ha : IsGeometricEnd B a.val := a.property.1
    obtain ⟨G, hG⟩ := ha
    refine ⟨⟨fun T t => (J.app T t).comp ((G.app T t).comp (P.app T t)), ?_⟩, ?_⟩
    · intro S T v t x
      change J.app S (v ≫ t) (G.app S (v ≫ t) (P.app S (v ≫ t) (X.restrict v x))) =
        X.restrict v (J.app T t (G.app T t (P.app T t x)))
      rw [P.natural, G.natural, J.natural]
    · change (J.app (geometricSpec K) (𝟙 _)).comp
        ((G.app (geometricSpec K) (𝟙 _)).comp (P.app (geometricSpec K) (𝟙 _))) =
          j.comp (a.val.comp p)
      rw [hJ, hG, hP]
  · intro σ hσ x
    exact (congrArg (fun u => j (a.val u)) (ep σ hσ x)).trans
      ((congrArg j (a.property.2 σ hσ (p x))).trans (ej σ hσ (a.val (p x))))

namespace ActualSplit

variable (D : ActualSplit B X F)

def extend : ↥(fixedEndRing B F) →+ ↥(fixedEndRing X F) where
  toFun := fixedComposite D.j D.p D.geometric_j D.geometric_p D.equivariant_j D.equivariant_p
  map_zero' := by
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change D.j 0 = 0
    exact map_zero D.j
  map_add' := by
    intro a b
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change D.j (a.val (D.p x) + b.val (D.p x)) = D.j (a.val (D.p x)) + D.j (b.val (D.p x))
    exact map_add D.j _ _

def compress : ↥(fixedEndRing X F) → ↥(fixedEndRing B F) :=
  fixedComposite D.p D.j D.geometric_p D.geometric_j D.equivariant_p D.equivariant_j

def split : ZarhinFactor ↥(fixedEndRing B F) ↥(fixedEndRing X F) where
  extend := D.extend
  compress := D.compress
  extend_mul := by
    intro a b
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change D.j (a.val (b.val (D.p x))) = D.j (a.val (D.p (D.j (b.val (D.p x)))))
    rw [D.retract]
  compress_extend := by
    intro a
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change D.p (D.j (a.val (D.p (D.j x)))) = a.val x
    rw [D.retract, D.retract]
  extend_compress := by
    intro a
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    rfl

theorem split_extend_apply (a : ↥(fixedEndRing B F)) (x : X.Points) :
    (D.split.extend a).val x = D.j (a.val (D.p x)) := rfl

theorem split_compress_apply (a : ↥(fixedEndRing X F)) (x : B.Points) :
    (D.split.compress a).val x = D.p (a.val (D.j x)) := rfl

end ActualSplit
end Q473.PolarBridge
