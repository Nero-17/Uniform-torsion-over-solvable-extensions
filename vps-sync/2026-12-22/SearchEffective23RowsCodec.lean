import SearchEffective23Rows
namespace Q473Plus.Effect.Payload
open Atlas
def atlasRowsEncode23 {n : ℕ} (rows : ProjectiveAtlasCode n) : ℕ :=
  Encodable.encode rows
def atlasRowsDecode23 (n index : ℕ) : Option (ProjectiveAtlasCode n) :=
  Encodable.decode index
theorem atlasRowsRoundtrip23 {n : ℕ} (rows : ProjectiveAtlasCode n) :
    atlasRowsDecode23 n (atlasRowsEncode23 rows) = some rows := Encodable.encodek _
theorem atlasRowsSource23 {K : Type} [Field K] (α : K) {n : ℕ} (index : ℕ)
    (E : Fin n → List (Formula K (Fin n))) :
    atlasDecode α index = some E ↔ ∃ rows : ProjectiveAtlasCode n,
      atlasRowsDecode23 n index = some rows ∧ ∀ i, atlasReadRow23 α (rows i) = E i := by
  rw [atlasDecode_rows23]
  simp only [atlasRowsDecode23,atlasReadRow_map23]
#print axioms atlasRowsSource23
end Q473Plus.Effect.Payload
