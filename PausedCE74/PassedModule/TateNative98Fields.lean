import TateNative98Small
namespace Q473Plus.Cad.Fiber7
theorem restrictedFieldsFinite98 {I C : Type} [Group C] [Finite C]
    {F Ω : I → Type} [∀ i, Field (F i)] [∀ i, Field (Ω i)]
    [∀ i, Algebra (F i) (Ω i)] [∀ i, IsGalois (F i) (Ω i)]
    (K : ∀ i, IntermediateField (F i) (Ω i)) [∀ i, FiniteDimensional (F i) (K i)]
    (ρ : ∀ i, (Ω i ≃ₐ[F i] Ω i) →* C) (d : ℕ)
    (degree : ∀ i, Module.finrank (F i) (K i) ≤ d) :
    (Set.range fun i => ((ρ i).comp (K i).fixingSubgroup.subtype).range).Finite := by
  obtain ⟨S,hS,hs⟩ := cadFields58 K ρ (fun _ => 1) d
    (normalizedImageFinite98 ρ (fun _ => 1)) (fun U _ => boundedInternalFinite98 U d) degree
  apply hS.subset
  rintro _ ⟨i,rfl⟩
  obtain ⟨H,hH,he⟩ := hs i
  have h : (MulAut.conj ((1 : C)⁻¹)).toMonoidHom = MonoidHom.id C := by
    ext x
    simp [MulAut.conj_apply]
  change ((ρ i).comp (K i).fixingSubgroup.subtype).range ∈ S
  rw [he,h,Subgroup.map_id]
  exact hH
end Q473Plus.Cad.Fiber7
