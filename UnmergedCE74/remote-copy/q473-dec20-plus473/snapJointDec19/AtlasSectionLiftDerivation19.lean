import Mathlib.Algebra.TrivSqZeroExt.Basic
import AtlasSectionTestList19
import AtlasSectionDerivativeDual19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [CommRing R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] {b c m : ℕ}

theorem lift_derivation19 (x v : Fin b → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (φ : R →ₐ[L] TrivSqZeroExt R R) (h : ∀ i, φ (x i) = ⟨x i,v i⟩) :
    ∃ δ : Derivation L R R, ∀ i, δ (x i) = v i := by
  have left (r : R) : (φ r).fst = r := by
    have hr : r ∈ Algebra.adjoin L (Set.range x) := by rw [full]; trivial
    induction hr using Algebra.adjoin_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha; rw [h]; rfl
    | algebraMap a => rw [φ.commutes]; rfl
    | add a b _ _ ha hb => rw [map_add,TrivSqZeroExt.fst_add,ha,hb]
    | mul a b _ _ ha hb => rw [map_mul,TrivSqZeroExt.fst_mul,ha,hb]
  let δ : Derivation L R R := {
    toFun := fun r => (φ r).snd
    map_add' := by intro a b; simp
    map_smul' := by intro a b; simp
    map_one_eq_zero' := by simp
    leibniz' := by
      intro a b
      change (φ (a*b)).snd = a • (φ b).snd + b • (φ a).snd
      rw [map_mul φ,TrivSqZeroExt.snd_mul,left,left]
      change a * (φ b).snd + (φ a).snd * b = a * (φ b).snd + b * (φ a).snd
      rw [mul_comm (φ a).snd] }
  refine ⟨δ,fun i => ?_⟩
  change (φ (x i)).snd = _
  rw [h]
  rfl
#print axioms lift_derivation19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
