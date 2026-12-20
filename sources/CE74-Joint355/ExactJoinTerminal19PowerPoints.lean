import Q473Plus.Lie.EffectiveOutput
import Q473.DepthBridge.FinitePowers
namespace Q473Plus.Lie.Terminal19Fields
open Q473.Fields
section
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- The finite Galois subextensions fixed by a normal subgroup detect its closure
in the Krull topology. -/
theorem topologicalClosure_eq_iInf_fixingSubgroup
    (H : Subgroup (Ω ≃ₐ[K] Ω)) [H.Normal] :
    H.topologicalClosure = ⨅ (L : IntermediateField K Ω) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (_ : H ≤ L.fixingSubgroup), L.fixingSubgroup := by
  apply le_antisymm
  · refine le_iInf fun L => le_iInf fun _ => le_iInf fun _ => le_iInf fun hL => ?_
    exact H.topologicalClosure_minimal hL (InfiniteGalois.fixingSubgroup_isClosed L)
  · let C : ClosedSubgroup (Ω ≃ₐ[K] Ω) :=
      ⟨H.topologicalClosure, H.isClosed_topologicalClosure⟩
    have hC : (IntermediateField.fixedField H.topologicalClosure).fixingSubgroup =
        H.topologicalClosure := InfiniteGalois.fixingSubgroup_fixedField C
    have : H.topologicalClosure.Normal := H.is_normal_topologicalClosure
    intro σ hσ
    rw [← hC]
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    let L := FiniteGaloisIntermediateField.adjoin K ({x} : Set Ω)
    have hL : L.toIntermediateField ≤ IntermediateField.fixedField H.topologicalClosure := by
      unfold L
      rw [FiniteGaloisIntermediateField.adjoin_val,
        IntermediateField.normalClosure_le_iff_of_normal, IntermediateField.adjoin_le_iff]
      exact Set.singleton_subset_iff.mpr hx
    have hH : H ≤ L.toIntermediateField.fixingSubgroup :=
      H.le_topologicalClosure.trans
        ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp hL)
    simp only [Subgroup.mem_iInf] at hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp
      (hσ L.toIntermediateField L.finiteDimensional L.isGalois hH) x
        (FiniteGaloisIntermediateField.subset_adjoin K {x} (Set.mem_singleton x))

end

variable (K : Type*) [Field K] [CharZero K]

theorem layer_fixingSubgroup_eq (h : ℕ) :
    (solvableLayer K h).fixingSubgroup =
      (Subgroup.derivedSeries (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) h).topologicalClosure := by
  apply le_antisymm
  · rw [topologicalClosure_eq_iInf_fixingSubgroup]
    refine le_iInf fun E => le_iInf fun hf => le_iInf fun hg => le_iInf fun he => ?_
    let _ : FiniteDimensional K E := hf
    let _ : IsGalois K E := hg
    have hle := le_solvableLayer K E (derivedSeries_eq_bot_of_le_fixingSubgroup E he)
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff E σ).mpr fun x hx =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x (hle hx)
  · exact Subgroup.topologicalClosure_minimal _
      (derivedSeries_le_layer_fixingSubgroup K h)
      (InfiniteGalois.fixingSubgroup_isClosed _)


end Q473Plus.Lie.Terminal19Fields

namespace Q473Plus.Lie
open Q473.Variety Q473.DepthBridge Q473.Main Q473.Fields Q473.ModelBridge

theorem terminal19_power_two {K : Type} [Field K] {A : AbelianVariety K}
    {g : ℕ} (P : FinitePower A g)
    (base : ∀ σ : Gal K, ∀ z : A.Points, (2 : ℕ) • z = 0 → σ • z = z) :
    ∀ σ : Gal K, ∀ z : P.variety.Points, (2 : ℕ) • z = 0 → σ • z = z := by
  intro σ z hz
  apply P.points.injective
  funext j
  rw [← P.proj_apply, ← P.proj_apply, GroundMap.equivariant]
  exact base σ _ (by rw [← map_nsmul, hz, map_zero])

theorem terminal19_division_fixed {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K)
    (base : ∀ σ : Gal K, ∀ z : A.Points, (2 : ℕ) • z = 0 → σ • z = z)
    (h : ℕ) : division A.Points (2 ^ (2 ^ h)) ≤ torsionOver A (solvableLayer K h) := by
  intro x hx
  refine ⟨?_, 2 ^ (2 ^ h), by positivity, hx⟩
  have hs : (solvableLayer K h).fixingSubgroup ≤ MulAction.stabilizer (Gal K) x := by
    rw [Terminal19Fields.layer_fixingSubgroup_eq]
    let J : Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
      MulAction.stabilizer (Gal K) x
    have ho : IsOpen (J : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) :=
      A.point_stabilizer_isOpen x
    refine Subgroup.topologicalClosure_minimal _ ?_ (J.isClosed_of_isOpen ho)
    intro σ hσ
    exact derived_fixes_two_power base h σ hσ x hx
  exact fun σ hσ => hs hσ

theorem terminal19_power_embedding {K : Type} [Field K] [NumberField K]
    (analytic : GeometricUniformisation) (A : AbelianVariety K) (dim : A.dim = 1)
    {g : ℕ} (P : FinitePower A g)
    (base : ∀ σ : Gal K, ∀ z : A.Points, (2 : ℕ) • z = 0 → σ • z = z)
    (h : ℕ) :
    Nonempty ((Fin g → Fin 2 → ZMod (2 ^ (2 ^ h))) ↪
      ↥(P.variety.fieldTorsion (solvableLayer K h))) := by
  obtain ⟨ι,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 A
  have equiv : Nonempty (↥(division A.Points (2 ^ (2 ^ h))) ≃+
      (Fin 2 → ZMod (2 ^ (2 ^ h)))) := by
    have eq := A.divisionEquiv ι e (2 ^ (2 ^ h)) (by positivity)
    rw [dim, mul_one] at eq
    exact ⟨eq⟩
  obtain ⟨t⟩ := equiv
  let F := Fin g → Fin 2 → ZMod (2 ^ (2 ^ h))
  let z : F → P.variety.Points := fun x => P.points.symm (fun j => (t.symm (x j)).val)
  have hz (x : F) : z x ∈ division P.variety.Points (2 ^ (2 ^ h)) := by
    change (2 ^ (2 ^ h) : ℕ) • z x = 0
    apply P.points.injective
    rw [map_nsmul, map_zero]
    unfold z
    rw [P.points.apply_symm_apply]
    funext j
    exact (t.symm (x j)).property
  let f : F → ↥(torsionOver P.variety (solvableLayer K h)) :=
    fun x => ⟨z x, terminal19_division_fixed P.variety (terminal19_power_two P base) h (hz x)⟩
  refine ⟨Function.Embedding.trans (⟨f, ?_⟩ : F ↪ _) 
    (P.variety.fieldTorsionEquiv (solvableLayer K h)).symm.toEquiv.toEmbedding⟩
  intro x y he
  have heq : z x = z y := congrArg Subtype.val he
  have hh := P.points.symm.injective heq
  funext j
  exact t.symm.injective (Subtype.ext (congrFun hh j))

end Q473Plus.Lie

