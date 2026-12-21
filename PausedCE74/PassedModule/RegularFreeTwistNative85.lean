import LieSeparatingElementNative87

namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)

theorem regular_free_twist85 {F : Type} [Group F] (ρ : Γ →* F)
    (L : IntermediateField K Ω) [FiniteDimensional K L]
    (kernel : L.fixingSubgroup = ρ.ker) :
    ∃ v : F → Ω, (∀ g : Γ, ∀ x, v (ρ g * x) = g (v x)) ∧
      ∀ u : F, v u = v 1 → u = 1 := by
  classical
  obtain ⟨a,sep⟩ := separating_element_native87 (K := K) (L := ↥L) (E := Ω)
  let b : L := if a = 0 then 1 else a
  have nz : (b : Ω) ≠ 0 := by
    by_cases ha : a = 0
    · simp [b,ha]
    · simpa [b,ha] using (show (a : Ω) ≠ 0 from fun h => ha (Subtype.ext h))
  have detect (g : Γ) (h : g (b : Ω) = b) : ρ g = 1 := by
    have ea : g (a : Ω) = a := by
      by_cases ha : a = 0
      · simp [ha]
      · simpa [b,ha] using h
    have res : g.toAlgHom.comp L.val = L.val :=
      @sep (g.toAlgHom.comp L.val) L.val ea
    change g ∈ ρ.ker
    rw [← kernel]
    apply (IntermediateField.mem_fixingSubgroup_iff L g).mpr
    intro x hx
    exact DFunLike.congr_fun res (⟨x,hx⟩ : L)
  let v : F → Ω := fun x => if h : ∃ g, ρ g = x then Classical.choose h (b : Ω) else 0
  have val (g : Γ) : v (ρ g) = g (b : Ω) := by
    have ex : ∃ h, ρ h = ρ g := ⟨g,rfl⟩
    dsimp only [v]
    rw [dif_pos ex]
    have mem : g⁻¹ * Classical.choose ex ∈ L.fixingSubgroup := by
      rw [kernel, MonoidHom.mem_ker, map_mul, map_inv, Classical.choose_spec ex, inv_mul_cancel]
    have eq := (IntermediateField.mem_fixingSubgroup_iff L _).mp mem _ b.property
    change g.symm (Classical.choose ex (b : Ω)) = b at eq
    exact (g.apply_symm_apply _).symm.trans (congrArg g eq)
  have atOne : v 1 = (b : Ω) := by simpa using val 1
  refine ⟨v,?_,?_⟩
  · intro g x
    by_cases hx : ∃ h, ρ h = x
    · obtain ⟨h,rfl⟩ := hx
      rw [← map_mul, val, val]
      rfl
    · have out : ¬∃ h, ρ h = ρ g * x := by
        rintro ⟨h,hh⟩
        exact hx ⟨g⁻¹*h, by rw [map_mul,map_inv,hh,inv_mul_cancel_left]⟩
      simp only [v, dif_neg out, dif_neg hx, map_zero]
  · intro u hu
    have vu : v u = (b : Ω) := hu.trans atOne
    by_cases hx : ∃ h, ρ h = u
    · obtain ⟨h,rfl⟩ := hx
      exact detect h ((val h).symm.trans vu)
    · exact (nz (vu.symm.trans (show v u = 0 by simp only [v,dif_neg hx]))).elim

#print axioms regular_free_twist85
end Q473Plus.Lie.Grid.Model
