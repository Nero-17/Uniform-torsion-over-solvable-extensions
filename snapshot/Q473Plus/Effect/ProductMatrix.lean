import Q473Plus.Effect.GroundMatrix
import Q473Plus.Effect.FourGround
import Q473Plus.Effect.InvariantGround
noncomputable section
namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473Plus.Effect.Coleman
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
  (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)
  {E R : Type} [Ring E] [Ring R] (identify : E ≃+* ↥(geometricEndRing P.variety))
  {L : Subring R} (e : ↥(groundOrder A) ≃+* ↥L)

def groundFourEquiv : ↥(groundOrder P.variety) ≃+* Matrix (Fin 4) (Fin 4) (groundOrder A) :=
  RingEquiv.ofBijective (groundBlocks (fourInc B P) (fourProj B P) (four_split B P) (four_sum B P))
    ⟨blocks_inj _ _ _ _,blocks_surj _ _ _ _⟩

def productMatrix : ↥(invariantRing (realConjugation P.variety identify)) →+* Matrix (Fin 4) (Fin 4) R :=
  (((L.subtype.comp e.toRingHom).mapMatrix).comp (groundFourEquiv B P).toRingHom).comp
    (invariantGround P.variety identify).toRingHom

theorem productMatrix_inj : Function.Injective (productMatrix B P identify e) := by
  intro x y h
  apply (invariantGround P.variety identify).injective
  apply (groundFourEquiv B P).injective
  exact Matrix.ext fun i j => e.injective (Subtype.ext
    (congrArg (fun M : Matrix (Fin 4) (Fin 4) R => M i j) h))

theorem productMatrix_integral (x : invariantRing (realConjugation P.variety identify)) (i j : Fin 4) :
    productMatrix B P identify e x i j ∈ L :=
  (e (groundFourEquiv B P (invariantGround P.variety identify x) i j)).property

theorem productMatrix_lift (M : Matrix (Fin 4) (Fin 4) R) (h : ∀ i j, M i j ∈ L) :
    ∃ x, productMatrix B P identify e x = M := by
  let N := Matrix.of fun i j => e.symm ⟨M i j,h i j⟩
  let q := (invariantGround P.variety identify).trans (groundFourEquiv B P)
  refine ⟨q.symm N,Matrix.ext fun i j => ?_⟩
  change (e (q (q.symm N) i j)).val = M i j
  rw [q.apply_symm_apply]
  exact congrArg Subtype.val (e.apply_symm_apply ⟨M i j,h i j⟩)
end Q473Plus.Effect.RankTables
