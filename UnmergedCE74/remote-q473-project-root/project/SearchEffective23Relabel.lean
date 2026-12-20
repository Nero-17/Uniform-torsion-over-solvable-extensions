import SearchEffective23RowsCodec
import Q473Plus.Effect.EquationAtlasCheck
namespace Q473Plus.Effect.Payload
open Atlas
variable {K : Type} [Field K] {n : ℕ} (α : K) (ρ : Fin n → Fin n)

theorem atlasCoefficients_relabel23 (a : Formula Coeff (Fin n)) :
    atlasCoefficients (value α) (a.relabel ρ) =
      (atlasCoefficients (value α) a).relabel ρ := by
  induction a <;> simp_all [atlasCoefficients,Formula.relabel]

def atlasRelabelRows23 (rows : ProjectiveAtlasCode n) : ProjectiveAtlasCode n :=
  fun i => (rows i).map (fun a => a.relabel ρ)

theorem atlasRelabel_decode23 (rows : ProjectiveAtlasCode n) :
    atlasDecode α (atlasRowsEncode23 (atlasRelabelRows23 ρ rows)) =
      some (fun i : Fin n => (atlasReadRow23 α (rows i)).map (fun a => a.relabel ρ)) := by
  apply (atlasRowsSource23 α _ _).mpr
  refine ⟨atlasRelabelRows23 ρ rows, atlasRowsRoundtrip23 _,fun i => ?_⟩
  rw [atlasReadRow_map23,atlasReadRow_map23]
  unfold atlasRelabelRows23
  rw [List.map_map,List.map_map]
  exact congrArg (fun f => (rows i).map f) (funext (atlasCoefficients_relabel23 α ρ))

#print axioms atlasRelabel_decode23
end Q473Plus.Effect.Payload
