import Q473Plus.Effect.CotangentFrames
import Q473Plus.Effect.OverlapCoordinate
import Q473Plus.Effect.SmoothImageRing
import Q473Plus.Effect.SchemeCitations
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
variable {X : Scheme.{0}} [IsIntegral X] {k I J : Type} [Field k] [CharZero k] [Fintype I]
  (π : X ⟶ Spec (CommRingCat.of k)) [Smooth π] [X.IsSeparated]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem frame_image (refs : SchemeReferences) [Finite J] (U : J → X.Opens)
    (aff : ∀ i, IsAffineOpen (U i)) (cov : iSup U = ⊤)
    (L : X.Modules) (can : fixedCanonical π L) (n m : I → ℕ)
    (M : X.Modules) (frames : cotangentFrames π n m M) :
    letI := baseField π
    ∀ (x : ∀ i, Fin (n i) → X.functionField) (c : I → X.functionField),
    productWord k m x c ≠ 0 → regularProduct k m x c 1 →
    (∀ i j, regularProduct k m x c (x i j)) →
    Algebra.IsAlgebraic (IntermediateField.adjoin k
      (Set.range fun p : Σ i, Fin (n i) => x p.1 p.2)) X.functionField →
    bigImage k M := by
  letI := baseField π
  obtain ⟨hz,e,frame⟩ := frames
  obtain ⟨ι,fin,W,ne,av,cover,_,b,_,_,_⟩ := canonical_transition_atlas π U aff cov L can
  letI : ∀ i, Algebra k Γ(X,W i) := fun i => (baseRing π (W i)).toAlgebra
  letI : ∀ i, IsScalarTower k Γ(X,W i) X.functionField := fun _ => affine_base_tower π
  letI : ∀ i, IsFractionRing Γ(X,W i) X.functionField :=
    fun i => functionField_isFractionRing_of_isAffineOpen X _ (av i)
  have hp (i : ι) : genericPoint X ∈ W i :=
    ((genericPoint_spec X).mem_open_set_iff (W i).isOpen).mpr (by simpa using ne i)
  intro x c hn h0 h1 ha
  apply cotangent_image M e W cover hp _ hz x c hn h0 h1 ha
  intro i
  letI := refs.normal π (W i) (av i)
  obtain ⟨frac,ic,noeth,base,lift⟩ := smooth_image_ring π (W i) (av i) (hp i)
  let B := overlapBasis X.functionField (nonZeroDivisors Γ(X,W i)) (b i)
  refine ⟨(imageRing π (W i)).toSubring,frac,ic,noeth,_,B,base,lift,?_,?_⟩
  · intro j t ht
    obtain ⟨u,rfl⟩ := lift ⟨t,ht⟩
    exact overlapCoordinate X.functionField (b i) j u
  · intro p
    change e (blockBasis n m B p) ∈ Set.range (M.presheaf.germ (W i) _ (hp i))
    rw [frame (W i) (av i) (hp i) _ (b i)]
    exact Submodule.subset_span (Set.mem_range_self p)
end Q473Plus.Effect.Degree
