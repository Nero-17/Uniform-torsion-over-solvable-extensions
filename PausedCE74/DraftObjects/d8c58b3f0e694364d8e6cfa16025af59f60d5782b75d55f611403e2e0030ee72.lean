import Audit07Join
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Coset.Card

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields CornerTransport Q473.Division Q473.GroupTheory Q473.Rank

theorem audit09_fixed_field_trace_bound
    (rank : ℕ → ℕ → ℕ) (tables : ℕ → ℕ → (s : ℕ) → Finset (ProductTable s))
    (ambient : ∀ a b, ∀ j : ProductEntry a b,
      ∃ (B : AbelianVariety j.K) (P : BinaryProduct j.variety B)
        (W : FinitePower P.variety 4) (k : ℕ), k ≤ rank a b ∧
        ∃ D : Coordinates (1 : groundOrder W.variety) k,
          regularCoefficients D ∈ tables a b k ∧ (tableTrace (regularCoefficients D)).det ≠ 0)
    (estimate : ∀ k s, EuclideanVolumeEstimate k s)
    (g d r : ℕ) (hr : r ≤ 4 * g ^ 2)
    {F L : Type} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L] (ρ : (L ≃ₐ[F] L) →* (Matrix (Fin r) (Fin r) (ZMod 3))ˣ) :
    let b := d * 3 ^ (16 * g ^ 4)
    let family := cornerCatalog (rank g b) (tables g b)
    d * Module.finrank F (IntermediateField.fixedField ρ.ker) ≤ b ∧
      ∀ j : ProductEntry g b, ∃ k ≤ family.sup Sigma.fst,
        ∃ E : Coordinates (1 : productOrder j) k,
          regularCoefficients E ∈ tableSlice family k ∧
          (tableTrace (regularCoefficients E)).det.natAbs ≤
            (tableSlice family k).sup (fun t => (tableTrace t).det.natAbs) := by
  classical
  obtain ⟨hdeg, cover⟩ := geometric_degree_of_fixed_field rank tables ambient estimate
    g d r hr ρ
  refine ⟨hdeg, ?_⟩
  intro j
  obtain ⟨k, hk, E, hE⟩ := cover j
  exact ⟨k, hk, E, hE, Finset.le_sup
    (f := fun t : ProductTable k => (tableTrace t).det.natAbs) hE⟩

#print axioms audit09_fixed_field_trace_bound
end Q473Plus.Effect.RankTables
