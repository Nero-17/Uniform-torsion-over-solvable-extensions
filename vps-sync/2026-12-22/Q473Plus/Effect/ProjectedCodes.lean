import Q473Plus.Effect.FixedProjection
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (A : Ranked K)
    {Code : Type} (image : ℕ → Code → Code)

def projectedCodes (n : ℕ) (u : Code) : ℕ → Code :=
  fun i => Nat.rec u (fun k c => image (n - (k+1)) c) (n-i)

theorem projectedCodes_zero (n : ℕ) (u : Code) : projectedCodes image n u n = u := by
  simp [projectedCodes]

theorem projectedCodes_step (n : ℕ) (u : Code) (i : ℕ) (h : i < n) :
    projectedCodes image n u i = image i (projectedCodes image n u (i+1)) := by
  unfold projectedCodes
  conv_lhs => rw [show n-i = (n-(i+1))+1 by omega]
  simp only
  rw [show n-(n-(i+1)+1) = i by omega]

theorem projectedCodes_geometry [Smooth A.family.π]
    (denote : ∀ i, Code → Set ↥(A.family.powers.W i))
    (spec : ∀ i c, denote i (image i c) = A.family.powers.p i '' denote (i+1) c)
    (n : ℕ) (u : Code) (op : IsOpen (denote n u)) (ne : (denote n u).Nonempty) :
    let V := fun i => denote i (projectedCodes image n u i)
    V n = denote n u ∧ (∀ i ≤ n, IsOpen (V i) ∧ (V i).Nonempty) ∧
      (∀ i < n, V i = A.family.powers.p i '' V (i+1)) := by
  let V := fun i => denote i (projectedCodes image n u i)
  have top : V n = denote n u := by simp [V,projectedCodes_zero]
  have proj (i : ℕ) (h : i < n) : V i = A.family.powers.p i '' V (i+1) := by
    unfold V
    rw [projectedCodes_step image n u i h,spec]
  refine ⟨top,?_,proj⟩
  intro i hi
  change IsOpen (V i) ∧ (V i).Nonempty
  induction hi using Nat.decreasingInduction with
  | self => exact top.symm ▸ And.intro op ne
  | of_succ i hi ih =>
    rw [proj i hi]
    exact ⟨(A.family.powers.p i).isOpenMap _ ih.1,ih.2.image _⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

