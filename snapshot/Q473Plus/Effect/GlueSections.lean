import Q473Plus.Effect.SheafRecipe
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {J : Type} {n : ℕ}
  (M : X.Modules) (U : J → X.Opens) (u : ∀ j, Γ(M,U j))
  (r : ∀ j, Fin n → Γ(X,U j))

theorem glue_sections (cover : iSup U = ⊤)
    (compat : ∀ k i j,
      M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (r i k • u i) =
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (r j k • u j)) :
    ∃ s : Fin n → Γ(M,⊤), ∀ i k,
      M.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op (s k) = r i k • u i := by
  have ex (k : Fin n) := TopCat.Sheaf.existsUnique_gluing' ⟨_, M.isSheaf⟩ U ⊤
    (fun i => homOfLE le_top) (by simp [cover]) (fun i => r i k • u i) (compat k)
  choose s hs using fun k => (ex k).exists
  exact ⟨s, fun i k => hs k i⟩

theorem local_nonzero {F : Type} [Field F] (x : Spec (CommRingCat.of F) ⟶ X)
    (s : Fin n → Γ(M,⊤)) (i : J) (h : ⊤ ≤ x ⁻¹ᵁ U i)
    (hu : fibreValue M x (u i) h ≠ 0) (unit : ∃ k, IsUnit (r i k))
    (res : ∀ k, M.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op (s k) = r i k • u i) :
    ∃ k, fibreValue M x (s k) le_rfl ≠ 0 := by
  obtain ⟨k,hk⟩ := unit
  refine ⟨k, ?_⟩
  rw [fibre_res M x (s k) h, res, fibre_smul]
  exact smul_ne_zero ((hk.map (x.appLE (U i) ⊤ h ≫
    (Scheme.ΓSpecIso (.of F)).hom).hom).ne_zero) hu
end
end Q473Plus.Effect.Payload
