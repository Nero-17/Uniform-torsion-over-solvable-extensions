import NumericCheck
import NumericOutput

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily Atlas
variable {K I : Type} [Field K] [DecidableEq K] [Fintype I]
  {n m : I → ℕ} (c : ℕ → K) (g : ∀ i, Fin (m i) → Formula K (Fin (n i)))

def numericBound (h : ∀ i k, ∃ a, numericCheck c (g i) k a = true) : ℕ :=
  ∑ i, ∏ k, numericUniBound c (numericIndex c (g i) k (h i k))

theorem numericBoundSpec [NumberField K] {L : Type} [Field L] [Algebra K L]
    (hc : Function.Surjective c)
    {T B : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t]
    (s : B ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference)
    (dim : topologicalKrullDim T = 1) (chart : ∀ i, (Fin (n i) → L) → T)
    (answer : ExactAnswer t ref (fun Z => IsClosed Z ∧ genericPoint T ∉ Z ∧
      (∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ →
        y (IsLocalRing.closedPoint K) ∈ Z) ∧
      NumericCover Z chart (fun i => Set.range fun j => (g i j).poly id))) :
    ∃ h, ExactAnswer t ref (fun Z => Z.Finite ∧ Z.ncard ≤ numericBound c g h ∧
      Degree.familyBound (wholeCurveProduct t s) (numericBound c g h)) := by
  obtain ⟨⟨p,nz,mem⟩,sound⟩ := numericOutput t s ref dim chart
    (fun i => Set.range fun j => (g i j).poly id) answer
  have h := fun i k => numericCheckHit c (g i) k hc (p i k) (nz i k) (mem i k)
  have good := fun i k => numericIndexSpec c (g i) k hc (h i k)
  let q := fun i k => numericUni c (numericIndex c (g i) k (h i k))
  have le : numericDegree q ≤ numericBound c g h := by
    unfold numericDegree numericBound
    apply Finset.sum_le_sum
    intro i _
    exact Finset.prod_le_prod' (fun k _ => numericUni_degree c (numericIndex c (g i) k (h i k)))
  obtain ⟨R,ring,dom,alg,j,imm,r,base,fin,bd,count⟩ :=
    sound q ⟨fun i k => (good i k).1, fun i k => (good i k).2⟩
  refine ⟨h,R,ring,dom,alg,j,imm,r,base,fin,bd.trans le,?_⟩
  intro b hb
  obtain ⟨finite,card⟩ := count b hb
  exact ⟨finite,card.trans le⟩

end Q473Plus.Effect.Payload
