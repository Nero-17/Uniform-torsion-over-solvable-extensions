import CadFrameAdjoinFinite

namespace Q473Plus.Cad

theorem frame_adjoin_index2970 {K Ω W ι J : Type*}
    [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [AddCommGroup W] [Module (ZMod 3) W] [Finite J] [Finite ι]
    (χ : (Ω ≃ₐ[K] Ω) →* (W ≃ₗ[ZMod 3] W))
    (r : W → ι → Ω) (sep : Function.Injective r)
    (gal : ∀ σ w j, r (χ σ w) j = σ (r w j))
    (b : Module.Basis J (ZMod 3) W) :
    let L := IntermediateField.adjoin K (Set.range (fun p : W × ι => r p.1 p.2))
    FiniteDimensional K L ∧ IsOpen (L.fixingSubgroup : Set (Ω ≃ₐ[K] Ω)) ∧
      L.fixingSubgroup.index = Nat.card χ.range := by
  dsimp only
  have fd := frame_coords_adjoin_finite2970 (K := K)
    (fun p : J × ι => r (b p.1) p.2)
  rw [frame_basis_adjoin_eq2970 χ r sep gal b] at fd
  refine ⟨fd.1, fd.2, ?_⟩
  have hk := frame_adjoin_kernel2970 χ r sep gal (fun w => w)
    (fun a ha => LinearEquiv.ext ha)
  rw [hk]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivRange χ).toEquiv

end Q473Plus.Cad
