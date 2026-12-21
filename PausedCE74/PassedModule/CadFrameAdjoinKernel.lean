import Mathlib

namespace Q473Plus.Cad

variable {K Ω W ι J : Type*} [Field K] [Field Ω] [Algebra K Ω]
  [AddCommGroup W] [Module (ZMod 3) W]

theorem frame_adjoin_fixed_iff2970 (s : Set Ω) (σ : Ω ≃ₐ[K] Ω) :
    σ ∈ (IntermediateField.adjoin K s).fixingSubgroup ↔ ∀ x ∈ s, σ x = x := by
  constructor
  · intro h x hx
    exact h ⟨x, IntermediateField.subset_adjoin K s hx⟩
  · intro h
    let F : IntermediateField K Ω :=
      { carrier := {x | σ x = x}
        zero_mem' := map_zero σ
        one_mem' := map_one σ
        add_mem' := by intro x y hx hy; exact (map_add σ x y).trans (congrArg₂ (· + ·) hx hy)
        mul_mem' := by intro x y hx hy; exact (map_mul σ x y).trans (congrArg₂ (· * ·) hx hy)
        algebraMap_mem' := fun c => σ.commutes c
        inv_mem' := by intro x hx; exact (map_inv₀ σ x).trans (congrArg Inv.inv hx) }
    have le : IntermediateField.adjoin K s ≤ F :=
      IntermediateField.adjoin_le_iff.mpr (fun x hx => h x hx)
    intro x
    exact le x.property

theorem frame_adjoin_kernel2970
    (χ : (Ω ≃ₐ[K] Ω) →* (W ≃ₗ[ZMod 3] W))
    (r : W → ι → Ω) (sep : Function.Injective r)
    (gal : ∀ σ w j, r (χ σ w) j = σ (r w j))
    (b : J → W) (detect : ∀ a : W ≃ₗ[ZMod 3] W, (∀ i, a (b i) = b i) → a = 1) :
    (IntermediateField.adjoin K (Set.range (fun p : J × ι => r (b p.1) p.2))).fixingSubgroup =
      χ.ker := by
  apply SetLike.ext
  intro σ
  rw [frame_adjoin_fixed_iff2970, MonoidHom.mem_ker]
  constructor
  · intro fixed
    apply detect
    intro i
    apply sep
    funext j
    exact (gal σ (b i) j).trans (fixed _ ⟨(i,j), rfl⟩)
  · intro h x hx
    obtain ⟨⟨i,j⟩, rfl⟩ := hx
    exact (gal σ (b i) j).symm.trans (by rw [h]; rfl)

theorem frame_basis_adjoin_eq2970 [IsGalois K Ω]
    (χ : (Ω ≃ₐ[K] Ω) →* (W ≃ₗ[ZMod 3] W))
    (r : W → ι → Ω) (sep : Function.Injective r)
    (gal : ∀ σ w j, r (χ σ w) j = σ (r w j))
    (b : Module.Basis J (ZMod 3) W) :
    IntermediateField.adjoin K (Set.range (fun p : J × ι => r (b p.1) p.2)) =
      IntermediateField.adjoin K (Set.range (fun p : W × ι => r p.1 p.2)) := by
  have hb := frame_adjoin_kernel2970 χ r sep gal b (by
    intro a ha
    have eq : a.toLinearMap = (1 : W ≃ₗ[ZMod 3] W).toLinearMap := by
      apply b.ext
      exact ha
    exact LinearEquiv.ext (fun x => DFunLike.congr_fun eq x))
  have hall := frame_adjoin_kernel2970 χ r sep gal (fun w => w)
    (fun a ha => LinearEquiv.ext ha)
  exact (InfiniteGalois.fixedField_fixingSubgroup _).symm.trans
    ((congrArg IntermediateField.fixedField (hb.trans hall.symm)).trans
      (InfiniteGalois.fixedField_fixingSubgroup _))

end Q473Plus.Cad
