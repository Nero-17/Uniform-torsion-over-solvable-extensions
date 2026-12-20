import MetricActualGroundDegree
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
variable {K I : Type} [Field K] [NumberField K] (X : AbelianVariety K) (N : ℕ)
    (f : X.Points → I → AlgebraicClosure K)
    (nat : ∀ (a : Field.absoluteGaloisGroup K) x i,
      f (a • x) i = (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from a) (f x i))

include nat in
theorem metric_coord_open [Finite I] (inj : Function.Injective f) (x : X.Points) :
    IsOpen {a : Field.absoluteGaloisGroup K | a • x = x} := by
  have eq : {a : Field.absoluteGaloisGroup K | a • x = x} =
      ⋂ i : I, {a : Field.absoluteGaloisGroup K |
        (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from a) (f x i) = f x i} := by
    ext a
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · intro h i
      rw [← nat a x i,h]
    · intro h
      apply inj
      funext i
      exact (nat a x i).trans (h i)
  rw [eq]
  apply isOpen_iInter_of_finite
  intro i
  exact stabilizer_isOpen_of_isIntegral (K := K) (f x i)

include nat in
theorem metric_coord_level (L : IntermediateField K (AlgebraicClosure K))
    (eq : L.fixingSubgroup = (metricLevelStabilizer X N :
      Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))) :
    ∀ x : ↥(division X.Points N), ∀ i, f x.val i ∈ L := by
  intro x i
  have fixed : ∀ a ∈ L.fixingSubgroup, a (f x.val i) = f x.val i := by
    intro a ha
    rw [eq] at ha
    let g : Field.absoluteGaloisGroup K := a
    have hg : g ∈ metricLevelStabilizer X N := ha
    exact (nat g x.val i).symm.trans (congrArg (fun t => f t i) (hg x))
  have hm := (IntermediateField.mem_fixedField_iff L.fixingSubgroup (f x.val i)).2 fixed
  rwa [InfiniteGalois.fixedField_fixingSubgroup] at hm
end Q473Plus.Effect.RankTables
