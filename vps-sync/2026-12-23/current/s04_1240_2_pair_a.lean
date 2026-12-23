import Mathlib

open AlgebraicGeometry CategoryTheory
universe u

namespace Q473.CE74.Pair1240

variable {S X Y : Scheme.{u}}

/-- A point of a geometric fibre, with its base point left arbitrary. -/
def GeometricAgreement (f g : X ⟶ Y) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K]
    (p : Spec (CommRingCat.of K) ⟶ X), p ≫ f = p ≫ g

set_option backward.isDefEq.respectTransparency.types false in
theorem descend [IsReduced X] (i : Y ⟶ S) [IsSeparated i]
    (f g : X ⟶ Y) (hbase : f ≫ i = g ≫ i)
    (h : GeometricAgreement f g) : f = g := by
  refine ext_of_fromSpecResidueField_eq f g i Set.univ dense_univ ?_ hbase
  intro x _
  let K := AlgebraicClosure (X.residueField x)
  let j : Spec (CommRingCat.of K) ⟶ Spec (X.residueField x) :=
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) K))
  haveI : AlgebraicGeometry.Surjective j :=
    ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
  apply ext_of_isDominant_of_isSeparated i (by simp only [Category.assoc, hbase]) j
  simpa only [Category.assoc] using h K (j ≫ X.fromSpecResidueField x)

/-- Apply the reduced-source criterion to the restriction to torsion and
to the two values of the pairing for each pair of labels. -/
theorem kernel_and_marking {T A B M : Scheme.{u}} [IsReduced T] [IsReduced S]
    (incl : T ⟶ A) (phi : A ⟶ B) (zero : S ⟶ B) (t : T ⟶ S)
    (b : B ⟶ S) [IsSeparated b] (m : M ⟶ S) [IsSeparated m]
    (hb : (incl ≫ phi) ≫ b = t) (hz : zero ≫ b = 𝟙 S)
    {L : Type u} (pair standard : L → L → (S ⟶ M))
    (hp : ∀ a c, pair a c ≫ m = 𝟙 S) (hs : ∀ a c, standard a c ≫ m = 𝟙 S)
    (hk : GeometricAgreement (incl ≫ phi) (t ≫ zero))
    (he : ∀ a c, GeometricAgreement (pair a c) (standard a c)) :
    incl ≫ phi = t ≫ zero ∧ pair = standard := by
  constructor
  · exact descend b _ _ (by rw [hb, Category.assoc, hz, Category.comp_id]) hk
  · funext a c
    exact descend m _ _ ((hp a c).trans (hs a c).symm) (he a c)

end Q473.CE74.Pair1240
