import AtlasCutCharts
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
set_option maxHeartbeats 4600000

theorem atlasCutOrder {K I : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Fintype I] {T : I → Type} [∀ i, Finite (T i)]
    (eqs : ∀ i, Set (MvPolynomial (T i) K)) (D : ℕ)
    (good : ∀ i e, 1 ≤ e → e ≤ D → (cutRanked (eqs i) e).family.FibreAt ℂ)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked K) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) :
    ∃ b : I → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ D → Tree (cutRanked (eqs i) e) (b i e)) ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ D → ∀ {Y : Type} (chart : (Σ i, points (eqs i) L) → Y),
        Function.Surjective chart → Finite Y ∧ Nat.card Y ≤ degreeMaximum D (fun e => ∑ i, b i e) := by
  classical
  obtain ⟨b,hb,_⟩ := atlasCutCharts eqs D good solvers citations ext model
  refine ⟨b,hb,?_⟩
  intro L _ _ _ hd Y chart cover
  have hp : 1 ≤ Module.finrank K L := Module.finrank_pos
  have each (i : I) : Nonempty (points (eqs i) L ↪ Fin (b i (Module.finrank K L))) := by
    obtain ⟨f,hm,hs,he,⟨u⟩⟩ := field_fibre (L := L) (eqs i)
    obtain ⟨v⟩ := coefficient_embedding (eqs i) f hm hs he
    obtain ⟨w⟩ := coefficient_family_bound (eqs i) (fun i : Fin (Module.finrank K L) => f.coeff i.val)
      (cut_bound (eqs i) _ (hb i _ hp hd).sound)
    exact ⟨(u.trans v).trans w⟩
  let w : (Σ i, points (eqs i) L) ↪ Σ i, Fin (b i (Module.finrank K L)) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl I) (fun i => (each i).some)
  have := Finite.of_injective w w.injective
  have := Finite.of_surjective chart cover
  refine ⟨inferInstance, (Nat.card_le_card_of_surjective chart cover).trans
    ((Nat.card_le_card_of_injective w w.injective).trans ?_)⟩
  have h : (∑ i, b i (Module.finrank K L)) ≤ degreeMaximum D (fun e => ∑ i, b i e) :=
    Finset.le_sup (f := fun e => ∑ i, b i e) (Finset.mem_Icc.mpr ⟨hp,hd⟩)
  simpa [Nat.card_eq_fintype_card, Fintype.card_sigma] using h
#print axioms atlasCutOrder
end Q473Plus.Effect.Degree
