import HilbertDivisionLift
import HilbertMultiplication

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup

theorem hilbert_theta_principal {A S D : Scheme.{0}} (h : A ⟶ S) (d : D ⟶ S)
    {K : Type} [Field K] [CharZero K]
    (s : S ⟶ Spec (.of K)) [IsSeparated d]
    [IsSeparated h] [QuasiCompact h] [LocallyOfFiniteType h]
    [IsIntegral A] [IsIntegral D] [Smooth (h ≫ s)] [Smooth (d ≫ s)] (refs : SchemeCitations)
    (a : pullback h h ⟶ A) (ha : a ≫ h = pullback.fst h h ≫ h)
    (z : S ⟶ A) (hz : z ≫ h = 𝟙 S)
    (multiplicationTheorem : ∀ n : ℕ, 0 < n →
      Etale (HilbertGroup.multiplication a ha z hz n).val ∧
      IsFinite (HilbertGroup.multiplication a ha z hz n).val)
    (N : ℕ) (pos : 0 < N)
    (φ : A ⟶ D) (hφ : φ ≫ d = h)
    (e : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      HilbertFibre h b ≃ HilbertFibre d b)
    (hyperplane : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S)
      (x : HilbertFibre h b), (e L b (multiple a ha z hz x (2*N))).val = x.val ≫ φ) :
    ∃! ψ : A ⟶ D, (HilbertGroup.multiplication a ha z hz (2*N)).val ≫ ψ = φ ∧
      ψ ≫ d = h ∧ IsIso ψ ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (x : Spec (.of L) ⟶ A),
        x ≫ ψ = (e L (x ≫ h) ⟨x,rfl⟩).val := by
  let m := HilbertGroup.multiplication a ha z hz (2*N)
  obtain ⟨et,fin⟩ := multiplicationTheorem (2*N) (Nat.mul_pos (by decide) pos)
  refine hilbert_etale_principal h d s refs m.val m.property φ hφ
    (hilbert_division_lift h m.val m.property) e ?_
  intro L _ _ b x
  have eq : hilbertFibreMul h m.val m.property b x = multiple a ha z hz x (2*N) :=
    Subtype.ext (multiplication_apply a ha z hz (2*N) x)
  rw [eq]
  exact hyperplane L b x

end Q473Plus.Effect.Payload
