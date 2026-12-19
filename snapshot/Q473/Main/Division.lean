import Q473.Main.Real
import Q473.Division.GeometricBound

noncomputable section
namespace Q473.Main
open Q473.Variety Q473.Division

def DivisionClaim (g d : ℕ) : Prop :=
  ∃ C : ℕ, ∀ (K : Type) [Field K] [NumberField K] (A : AbelianVariety K),
    A.dim = g → Module.finrank ℚ K ≤ d →
    ∀ p : ℕ, ∀ [Fact p.Prime], RasmussenTamagawaCondition A p → p ≤ C

variable {g d : ℕ}

theorem division_of_support (hg : 0 < g) (hb : ∃ B, Supported g d B)
    (lombardo : ℕ → ℕ → ℕ)
    (comparison : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d →
      ∃ ι : AlgebraicClosure K →+* ℂ,
        Nonempty (A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle)))
    (images : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → ∀ p : ℕ, ∀ [Fact p.Prime],
      ∃ (D : Type) (_ : Group D) (_ : TopologicalSpace D) (_ : T1Space D)
        (ρ : Field.absoluteGaloisGroup K →* D), Continuous ρ ∧
        (∃ red : ρ.range → Fin ((2*A.dim)^2) → Fin ((2*A.dim)^2) → ZMod 3,
          Function.Injective red) ∧ ImageGeometry A p ρ.ker)
    (cm : ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K),
      A.dim = g → Module.finrank ℚ K ≤ d → ∀ p : ℕ, ∀ [Fact p.Prime],
      LombardoOnImages A p lombardo) :
    DivisionClaim g d := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨divisionPrimeBound g d (3 ^ (((2*g)^2)^2)) B lombardo, ?_⟩
  intro K _ _ A hdim hd p hp hcond
  obtain ⟨ι, ⟨e⟩⟩ := comparison A hdim hd
  obtain ⟨D, grp, top, sep, ρ, hρ, ⟨red, inj⟩, im⟩ := images A hdim hd p
  letI : Group D := grp
  letI : TopologicalSpace D := top
  letI : T1Space D := sep
  have hs : Supported A.dim d B := hdim.symm ▸ hB
  have hpos : 0 < A.dim := hdim.symm ▸ hg
  have hr := geometric_rasmussen_tamagawa A p hpos d hd ι e (fun _ _ => B)
    lombardo (fun hcm => supported_apply hs p hcm hd) ρ hρ red inj im (cm A hdim hd p) hcond
  rw [hdim] at hr
  exact hr

end Q473.Main
