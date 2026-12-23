import s04_1240_1_relative_operation_glue

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u v
noncomputable section
namespace Q473.RelativeOperation1240

variable {A S B : Scheme.{u}} (p : A ⟶ S) (j : B ⟶ S)
  (M : pullback p p ⟶ A) (hM : M ≫ p = base p)

def pullOperation (h : M ≫ p = base p) : pullback (base p) j ⟶ pullback p j :=
  pullback.lift (pullback.fst (base p) j ≫ M) (pullback.snd (base p) j)
    (by rw [Category.assoc, h]; exact pullback.condition)

def binaryChange (h : M ≫ p = base p) :
    pullback (q p j) (q p j) ⟶ pullback p j :=
  (comparison p j).inv ≫ pullOperation p j M h

include hM in
theorem binaryChange_comparison :
    (comparison p j).hom ≫ binaryChange p j M hM = pullOperation p j M hM := by
  rw [binaryChange, Iso.hom_inv_id_assoc]

include hM in
theorem binaryChange_fst :
    binaryChange p j M hM ≫ pullback.fst p j = forgetPair p j ≫ M := by
  simp [binaryChange, comparison, globalize, pullOperation]

include hM in
theorem binaryChange_over :
    binaryChange p j M hM ≫ q p j = base (q p j) := by
  simp [binaryChange, comparison, globalize, pullOperation, q]

variable (U : Scheme.OpenCover.{v} S)
  (m : ∀ i : U.I₀, pullback (q p (U.f i)) (q p (U.f i)) ⟶ pullback p (U.f i))

set_option backward.isDefEq.respectTransparency false in
theorem binaryChange_glue
    (hOver : ∀ i, m i ≫ q p (U.f i) = base (q p (U.f i)))
    (agree : ∀ i k, pullback.fst ((U.pullback₁ (base p)).f i)
        ((U.pullback₁ (base p)).f k) ≫ piece p U m i =
      pullback.snd _ _ ≫ piece p U m k) :
    ∃ N : pullback p p ⟶ A, ∃ h : N ≫ p = base p,
      ∀ i, binaryChange p (U.f i) N h = m i := by
  obtain ⟨N, ⟨h, res⟩, _⟩ := glue p U m hOver agree
  refine ⟨N, h, ?_⟩
  intro i
  apply pullback.hom_ext
  · exact (binaryChange_fst p (U.f i) N h).trans (res i)
  · exact (binaryChange_over p (U.f i) N h).trans (hOver i).symm

end Q473.RelativeOperation1240
