import Q473Plus.Effect.DegreeFamily
import Q473Plus.Effect.DegreePoint
import Q473Plus.Effect.DegreePointBase
import Q473Plus.Effect.DegreeMaximum
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry
variable {K J : Type} [Field K] {d : ℕ}

noncomputable def coefficientFamilyEmbedding (E : Set (MvPolynomial J K)) (a : Fin d → K) :
    coefficientFibre E d a ↪ (coefficientFamily E d).points (coefficientBase a) where
  toFun z := ⟨evalPoint a z.val, degree_point_base a z.val,
    fun h => z.property.1 ((mem_evalPoint_iff a z.val _).mp h),
    fun F hF i => (mem_evalPoint_iff a z.val _).mpr (z.property.2 F hF i)⟩
  inj' z w h := Subtype.ext (evalPoint_injective a (congrArg Subtype.val h))

def familyBound (F : Payload.GeometricFamily K) (B : ℕ) : Prop :=
  ∀ b, F.valid b → Finite (F.points b) ∧ Nat.card (F.points b) ≤ B

theorem coefficient_family_bound (E : Set (MvPolynomial J K)) (a : Fin d → K)
    {B : ℕ} (h : familyBound (coefficientFamily E d) B) :
    Nonempty (coefficientFibre E d a ↪ Fin B) := by
  obtain ⟨fin,le⟩ := h _ (coefficientBase_valid E a)
  exact ⟨(coefficientFamilyEmbedding E a).trans
    ((Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb le))⟩

theorem degree_family_charts {I L : Type} [Field L] [Algebra K L] [FiniteDimensional K L]
    [CharZero K] [Fintype I] {T : I → Type}
    (E : ∀ i, Set (MvPolynomial (T i) K)) (D : ℕ) (b : I → ℕ → ℕ)
    (bound : ∀ i e, 1 ≤ e → e ≤ D → familyBound (coefficientFamily (E i) e) (b i e))
    (hd : Module.finrank K L ≤ D)
    {Y : Type} (chart : (Σ i, points (E i) L) → Y) (cover : Function.Surjective chart) :
    Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (b i) :=
  degree_charts E D b (fun i e he hd a => coefficient_family_bound _ a (bound i e he hd))
    hd chart cover
end Q473Plus.Effect.Degree
