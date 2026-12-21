import TateNative58Degree
namespace Q473Plus.Cad.Fiber7
theorem normalizeFinite985 {I C : Type} [Group C]
    (D : I → Subgroup C) (a : I → C)
    (cad : ∃ S : Set (Subgroup C), S.Finite ∧
      ∀ i, ∃ H ∈ S, D i = H.map (MulAut.conj ((a i)⁻¹)).toMonoidHom) :
    (Set.range (fun i => (D i).map (MulAut.conj (a i)).toMonoidHom)).Finite := by
  obtain ⟨S, hS, hs⟩ := cad
  apply hS.subset
  rintro _ ⟨i, rfl⟩
  obtain ⟨H, hH, he⟩ := hs i
  change (D i).map (MulAut.conj (a i)).toMonoidHom ∈ S
  rw [he]
  have cancel : (H.map (MulAut.conj ((a i)⁻¹)).toMonoidHom).map
        (MulAut.conj (a i)).toMonoidHom = H := by
    apply SetLike.ext
    intro x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      change a i * ((a i)⁻¹ * z * ((a i)⁻¹)⁻¹) * (a i)⁻¹ ∈ H
      simpa [← mul_assoc] using hz
    · intro hx
      refine ⟨MulAut.conj ((a i)⁻¹) x, ⟨x, hx, rfl⟩, ?_⟩
      change a i * ((a i)⁻¹ * x * ((a i)⁻¹)⁻¹) * (a i)⁻¹ = x
      simp [← mul_assoc]
  rw [cancel]
  exact hH
end Q473Plus.Cad.Fiber7
