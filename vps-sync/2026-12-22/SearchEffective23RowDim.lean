import SearchEffective23RowsUse
import Q473Plus.Effect.DimensionAtlasCheck

namespace Q473Plus.Effect.Payload
open Atlas
variable {K : Type} [Field K] [DecidableEq K] [Encodable K] [NumberField K]
  (α : K) (solve : Query K Empty → Bool)
  {Ω : Type} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  (ref : Atlas.Query.SimmonsTowsner Ω)
  (correct : ∀ q, solve q = true ↔ Atlas.Query.holds id q (Empty.elim : Empty → Ω))

def atlasRowDim23 (n index code dim : ℕ) : Bool :=
  match atlasRowsDecode23 n index with
  | none => false
  | some rows =>
    let E := fun i => atlasReadRow23 α (rows i)
    if h : equationAtlasCheck solve E code = true then
      dimensionAtlasCheck solve ref correct E code h dim
    else false

theorem atlasRowDim_apply23 {n index code : ℕ}
    {E : Fin n → List (Formula K (Fin n))}
    (hd : atlasDecode α index = some E)
    (good : equationAtlasCheck solve E code = true) (dim : ℕ) :
    atlasRowDim23 α solve ref correct n index code dim =
      dimensionAtlasCheck solve ref correct E code good dim := by
  obtain ⟨rows,hr,he⟩ := (atlasRowsSource23 α index E).mp hd
  have eq : (fun i => atlasReadRow23 α (rows i)) = E := funext he
  subst E
  unfold atlasRowDim23
  rw [hr]
  dsimp only
  rw [dif_pos good]

theorem atlasRowDim_iff23 (n index code dim : ℕ) :
    atlasRowDim23 α solve ref correct n index code dim = true ↔
      ∃ E : Fin n → List (Formula K (Fin n)), atlasDecode α index = some E ∧
        ∃ good : equationAtlasCheck solve E code = true,
          dimensionAtlasCheck solve ref correct E code good dim = true := by
  constructor
  · intro hit
    have accepted : atlasRowsCheck23 α solve n index code = true := by
      unfold atlasRowDim23 at hit
      unfold atlasRowsCheck23
      cases h : atlasRowsDecode23 n index with
      | none => simp [h] at hit
      | some rows =>
        by_contra bad
        simp [h,bad] at hit
    obtain ⟨E,hd,good⟩ := (atlasRowsCheck_iff23 α solve n index code).mp accepted
    exact ⟨E,hd,good,(atlasRowDim_apply23 α solve ref correct hd good dim).symm.trans hit⟩
  · rintro ⟨E,hd,good,hit⟩
    exact (atlasRowDim_apply23 α solve ref correct hd good dim).trans hit

theorem atlasRowDim_unique23 {n index code dim : ℕ}
    (hit : atlasRowDim23 α solve ref correct n index code dim = true) :
    0 < dim ∧ ∃! E : Fin n → List (Formula K (Fin n)),
      atlasDecode α index = some E ∧ equationAtlasCheck solve E code = true ∧
        topologicalKrullDim (equationTarget E) = dim := by
  obtain ⟨E,hd,good,h⟩ := (atlasRowDim_iff23 α solve ref correct n index code dim).mp hit
  obtain ⟨pos,eq⟩ := (dimensionAtlasCheck_iff solve ref correct E code good dim).mp h
  exact ⟨pos,E,⟨hd,good,eq⟩,fun _ h' => Option.some.inj (h'.1.symm.trans hd)⟩

#print axioms atlasRowDim_iff23
#print axioms atlasRowDim_unique23
end Q473Plus.Effect.Payload
