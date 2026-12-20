import TowerSheetCoords
import TowerFibreImage

namespace Q473Plus.Cad

variable {G P : Type} [Group G] [MulAction G P]

theorem orbit_projection_surjective (S : Subgroup G) :
    Function.Surjective (fun x : P => Quotient.mk (MulAction.orbitRel (↥S) P) x) :=
  fun s => Quotient.exists_rep s

theorem orbit_translate_surjective {Y : Type} (f : P → Y)
    (hf : Function.Surjective f) (g : G) :
    Function.Surjective (fun x => f (g • x)) := by
  intro y
  obtain ⟨x, rfl⟩ := hf y
  exact ⟨g⁻¹ • x, by simp⟩

theorem orbit_projection_embeddings {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    (σ : G →* (Ω ≃ₐ[ℂ] Ω)) (H : Subgroup G) (N : ℕ → Subgroup G)
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, Algebra ℂ (K n)]
    {I : ℕ → Type} (y : ∀ n, I n → K n)
    (generate : ∀ n, IntermediateField.adjoin ℂ (Set.range (y n)) = ⊤)
    (star : ∀ n, {f : P → Quotient (MulAction.orbitRel (↥(H ⊔ N n)) P) //
      Function.Surjective f} → (K n →ₐ[ℂ] Ω))
    (contra : ∀ n (g : G) i, star n
      ⟨_, orbit_translate_surjective _ (orbit_projection_surjective (P := P) (H ⊔ N n)) g⁻¹⟩
        (y n i) = σ g (star n ⟨_, orbit_projection_surjective (H ⊔ N n)⟩ (y n i))) :
    ∃ pull : ∀ n, (G ⧸ (H ⊔ N n)) → (K n →ₐ[ℂ] Ω),
      (∀ n, pull n (↑(1 : G)) = star n ⟨_, orbit_projection_surjective (H ⊔ N n)⟩) ∧
      ∀ n (g : G) s z, σ g (pull n s z) = pull n (g • s) z := by
  exact orbit_sheet_coordinates σ H N y generate (P := P)
    (fun n => Quotient (MulAction.orbitRel (↥(H ⊔ N n)) P)) (fun _ => id)
    (fun _ => Function.Surjective) (fun n => orbit_projection_surjective (H ⊔ N n))
    (fun _ f hf g => orbit_translate_surjective f hf g) star contra

/-- The quotient supplies surjectivity and identifies the image in the
finite-monodromy criterion. Finiteness itself is a separate geometric input. -/
theorem orbit_fibre_image {B : Type} [Group B] (M : Subgroup G) [M.Normal]
    (μ : G →* B) :
    Function.Surjective (QuotientGroup.mk' M) ∧
      (QuotientGroup.mk' M).ker.map μ = M.map μ := by
  constructor
  · intro x
    exact Quotient.exists_rep x
  · rw [QuotientGroup.ker_mk']

end Q473Plus.Cad
