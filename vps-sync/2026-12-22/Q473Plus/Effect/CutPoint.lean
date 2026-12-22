import Q473Plus.Effect.CutCoefficient
import Q473Plus.Effect.FibreGeneralType
namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily MvPolynomial
variable {R E K J : Type} [Field R] [Field E] [Field K] [Algebra E K]
  (A : Set (MvPolynomial J R)) (d : ℕ)
noncomputable section
set_option maxHeartbeats 4000000
def openClosedMap (F : GeometricFamily R) (o : IsOpen F.base) (c : IsClosed F.total) :
    (F.closedOverOpen o c).X ⟶ F.X :=
  pullback.snd (F.openBase o).ι ((F.totalIdeal c).subschemeι ≫ F.π) ≫ (F.totalIdeal c).subschemeι
instance openClosedMap_mono (F : GeometricFamily R) (o : IsOpen F.base) (c : IsClosed F.total) :
    Mono (openClosedMap F o c) := by
  let i := (F.totalIdeal c).subschemeι
  let u := (F.openBase o).ι
  have h : IsImmersion (pullback.snd u (i ≫ F.π) ≫ i) := by unfold i u; infer_instance
  exact inferInstanceAs (Mono (pullback.snd u (i ≫ F.π) ≫ i))
theorem openClosedMap_sq (F : GeometricFamily R) (o : IsOpen F.base) (c : IsClosed F.total) :
    openClosedMap F o c ≫ F.π = (F.closedOverOpen o c).π ≫ (F.openBase o).ι := by
  unfold openClosedMap
  exact (Category.assoc _ _ _).trans (pullback.condition (f := (F.openBase o).ι) (g := (F.totalIdeal c).subschemeι ≫ F.π)).symm

def cutIncl : (cutFamily A d).X ⟶ (coefficientFamily A d).X :=
  openClosedMap (goodPiece A d) isOpen_univ (goodPiece_closed A d) ≫ (goodOpen R J d).ι

instance cutIncl_mono : Mono (cutIncl A d) := by
  have m := openClosedMap_mono (goodPiece A d) isOpen_univ (goodPiece_closed A d)
  exact @mono_comp _ _ _ _ _ (openClosedMap (goodPiece A d) isOpen_univ (goodPiece_closed A d)) m (goodOpen R J d).ι (inferInstanceAs (Mono (goodOpen R J d).ι))

def cutBase : (cutFamily A d).B ⟶ (coefficientFamily A d).B :=
  ((goodPiece A d).openBase isOpen_univ).ι

theorem cut_square : cutIncl A d ≫ (coefficientFamily A d).π =
    (cutFamily A d).π ≫ cutBase A d := by
  exact (Category.assoc (openClosedMap (goodPiece A d) isOpen_univ (goodPiece_closed A d))
    (goodOpen R J d).ι (coefficientFamily A d).π).trans
      (openClosedMap_sq (goodPiece A d) isOpen_univ (goodPiece_closed A d))

theorem cut_mem (x : (cutFamily A d).X) :
    cutIncl A d x ∈ (coefficientFamily A d).total := by
  let F := goodPiece A d
  let i := (F.totalIdeal (goodPiece_closed A d)).subschemeι
  let p := pullback.snd (F.openBase isOpen_univ).ι (i ≫ F.π)
  have h : i (p x) ∈ F.total := (F.totalIdeal_range (goodPiece_closed A d)).le ⟨p x,rfl⟩
  exact h

theorem cut_joint {Y : Scheme.{0}} (b : Spec (CommRingCat.of E) ⟶ (cutFamily A d).B)
    (i : Y ⟶ (cutFamily A d).X) (t : Y ⟶ Spec (CommRingCat.of E))
    (eq : i ≫ (cutFamily A d).π = t ≫ b)
    [IsImmersion (pullback.lift i t eq)]
    (q : Spec (CommRingCat.of K) ⟶ Y) [Mono q]
    (hq : q ≫ t = Spec.map (CommRingCat.ofHom (algebraMap E K)))
    {T : Scheme.{0}} (u v : T ⟶ Spec (CommRingCat.of K))
    (h : u ≫ q ≫ i ≫ cutIncl A d = v ≫ q ≫ i ≫ cutIncl A d)
    (e : u ≫ Spec.map (CommRingCat.ofHom (algebraMap E K)) =
         v ≫ Spec.map (CommRingCat.ofHom (algebraMap E K))) : u = v := by
  apply (cancel_mono q).mp
  apply (cancel_mono (pullback.lift i t eq)).mp
  apply pullback.hom_ext
  · apply (cancel_mono (cutIncl A d)).mp
    simpa only [Category.assoc,pullback.lift_fst_assoc] using h
  · simpa only [Category.assoc,pullback.lift_snd,hq] using e
#print axioms cut_joint
#print axioms cut_mem
end
end Q473Plus.Effect.Degree
