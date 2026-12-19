import Q473.Division.Lombardo

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety IntermediateField

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K]

/-- The geometric input to descent. The descended variety embeds into the
base change of A. The simple source maps onto it by an isogeny whose composite
with the embedding induces the given homomorphism on geometric points. -/
def StableCMImageModel (A : AbelianVariety K) : Prop :=
  ∀ (H : Subgroup (Field.absoluteGaloisGroup K)), IsClosed (H : Set (Field.absoluteGaloisGroup K)) →
    FiniteDimensional K (fixedField H) →
    ∀ (B : AbelianVariety (AlgebraicClosure K))
      (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points),
      SimpleCM B → RepresentedHom B A (Spec.map (CommRingCat.ofHom
        (algebraMap K (AlgebraicClosure K)))) f → f ≠ 0 →
      (∀ s ∈ H, ∀ x ∈ f.range, s • x ∈ f.range) →
      ∃ (Y : AbelianVariety (fixedField H))
        (i : B.sections (CMBasePoint (AlgebraicClosure K)) →+ Y.sections (fixedGeometricSpec H))
        (j : Y.obj.left ⟶ pullback A.obj.hom
          (Spec.map (CommRingCat.ofHom (algebraMap K (fixedField H))))),
        B.dim = Y.dim ∧
        RepresentedHom B Y (Spec.map (CommRingCat.ofHom
          (algebraMap (fixedField H) (AlgebraicClosure K)))) i ∧
        Function.Surjective i ∧ Finite i.ker ∧ IsClosedImmersion j ∧
        j ≫ pullback.snd _ _ = Y.obj.hom ∧
        ∀ x, (show geometricSpec K ⟶ A.obj from f x).left =
          (show fixedGeometricSpec H ⟶ Y.obj from i x).left ≫ j ≫ pullback.fst _ _

/-- The underlying map of a closed immersion over the fixed field induces
an equivariant additive equivalence onto the prescribed geometric image. -/
theorem cmImageDescent_of_stableCMImageModel (A : AbelianVariety K)
    (h : StableCMImageModel A) : CMImageDescent A := by
  classical
  intro H hc hfinite B f hB hrep hf hstable
  obtain ⟨Y, i, j, hdim, hi, hsurj, hker, hclosed, hbase, hcomp⟩ :=
    h H hc hfinite B f hB hrep hf hstable
  refine ⟨Y, hdim.symm, ⟨B, i, hB, hdim, hi, hsurj, hker⟩, ?_⟩
  choose lift hlift using hsurj
  let point : Y.sections (fixedGeometricSpec H) → f.range :=
    fun y => ⟨f (lift y), lift y, rfl⟩
  have hpoint (y : Y.sections (fixedGeometricSpec H)) :
      (show geometricSpec K ⟶ A.obj from (point y : A.Points)).left =
        (show fixedGeometricSpec H ⟶ Y.obj from y).left ≫ j ≫ pullback.fst _ _ := by
    exact (hcomp (lift y)).trans (by rw [hlift])
  have hfactor (x : B.sections (CMBasePoint (AlgebraicClosure K))) :
      (point (i x) : A.Points) = f x := by
    change (show geometricSpec K ⟶ A.obj from (point (i x) : A.Points)) =
      (show geometricSpec K ⟶ A.obj from f x)
    ext1
    exact (hpoint (i x)).trans (hcomp x).symm
  have hinj : Function.Injective point := by
    intro x y hxy
    change (show fixedGeometricSpec H ⟶ Y.obj from x) =
      (show fixedGeometricSpec H ⟶ Y.obj from y)
    ext1
    apply (cancel_mono j).mp
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, ← hpoint x, ← hpoint y, hxy]
    · rw [Category.assoc, Category.assoc, hbase]
      exact (show fixedGeometricSpec H ⟶ Y.obj from x).w.trans
        (show fixedGeometricSpec H ⟶ Y.obj from y).w.symm
  have honto : Function.Surjective point := by
    rintro ⟨y, x, rfl⟩
    exact ⟨i x, Subtype.ext (hfactor x)⟩
  have hadd : ∀ x y, point (x + y) = point x + point y := by
    intro x y
    have honto_i : Function.Surjective i := fun z => ⟨lift z, hlift z⟩
    obtain ⟨a, rfl⟩ := honto_i x
    obtain ⟨b, rfl⟩ := honto_i y
    apply Subtype.ext
    change (point (i a + i b) : A.Points) = (point (i a) : A.Points) + (point (i b) : A.Points)
    rw [← map_add, hfactor, hfactor, hfactor, map_add]
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' point hadd) ⟨hinj, honto⟩, ?_⟩
  intro s x
  change (show geometricSpec K ⟶ A.obj from
      (point (Y.restrict (fixedSpecAction H s) x) : A.Points)) =
    (show geometricSpec K ⟶ A.obj from
      (s : Field.absoluteGaloisGroup K) • (point x : A.Points))
  ext1
  rw [hpoint]
  change ((specAction (s : Field.absoluteGaloisGroup K)).left ≫
      (show fixedGeometricSpec H ⟶ Y.obj from x).left) ≫ j ≫ pullback.fst _ _ =
    (specAction (s : Field.absoluteGaloisGroup K)).left ≫
      (show geometricSpec K ⟶ A.obj from (point x : A.Points)).left
  exact (Category.assoc (specAction (s : Field.absoluteGaloisGroup K)).left
    (show fixedGeometricSpec H ⟶ Y.obj from x).left (j ≫ pullback.fst _ _)).trans
      (congrArg (fun z : (geometricSpec K).left ⟶ A.obj.left =>
        (specAction (s : Field.absoluteGaloisGroup K)).left ≫ z) (hpoint x).symm)

end Q473.Division
