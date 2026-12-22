import Q473Plus.InvariantFinite
namespace Q473Plus.Cad
variable {G R Ω : Type} [Group G] [Finite G] [CommRing R] [Algebra ℚ R] [Field Ω] [Algebra ℚ Ω]
theorem invariant_orbit_fixed (σ : G →* (R ≃ₐ[ℚ] R)) (x y : R →ₐ[ℚ] Ω)
    (h : ∀ r : R, (∀ g, σ g r = r) → x r = y r) :
    ∃ g : G, ∀ r, x (σ g r) = y r := by
  classical
  let _ := Fintype.ofFinite G
  let orbit (z : R →ₐ[ℚ] Ω) (g : G) := z.comp (σ g).toAlgHom
  let weights (z : R →ₐ[ℚ] Ω) : (R →ₐ[ℚ] Ω) →₀ Ω :=
    ∑ g : G, Finsupp.single (orbit z g) 1
  have hw : weights x = weights y := by
    apply (linearIndependent_algHom_toLinearMap ℚ R Ω)
    simp only [weights,map_sum,Finsupp.linearCombination_single,one_smul]
    apply LinearMap.ext
    intro r
    have he := h (∑ g : G, σ g r) (by
      intro a
      rw [map_sum]
      simpa only [Equiv.coe_mulLeft,map_mul,AlgEquiv.mul_apply] using
        (Equiv.sum_comp (Equiv.mulLeft a) (fun g => σ g r)))
    rw [map_sum,map_sum] at he
    rw [LinearMap.sum_apply, LinearMap.sum_apply]
    exact he
  have value (z : R →ₐ[ℚ] Ω) :
      weights z y = (↑(Finset.univ.filter (fun g => orbit z g = y)).card : Ω) := by
    simp only [weights,Finsupp.finsetSum_apply,Finsupp.single_apply,← Finset.sum_filter,
      Finset.sum_const,nsmul_eq_mul,mul_one]
  have he := congrArg (fun w : (R →ₐ[ℚ] Ω) →₀ Ω => w y) hw
  change weights x y = weights y y at he
  rw [value,value] at he
  have hcast : Function.Injective (Nat.cast : ℕ → Ω) := by
    intro a b hab
    have hq : (a : ℚ) = b := (algebraMap ℚ Ω).injective (by simpa using hab)
    exact_mod_cast hq
  have hpos := Finset.card_pos.mpr (show (Finset.univ.filter (fun g => orbit y g = y)).Nonempty from
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by ext r; simp [orbit]⟩⟩)
  rw [← hcast he] at hpos
  obtain ⟨g,hg⟩ := Finset.card_pos.mp hpos
  exact ⟨g,fun r => DFunLike.congr_fun (Finset.mem_filter.mp hg).2 r⟩

theorem invariant_orbit (σ : G →* (R ≃ₐ[ℚ] R)) (x y : R →ₐ[ℚ] Ω)
    (h : ∀ r : invariantAlgebra σ, x r.val = y r.val) :
    ∃ g : G, ∀ r, x (σ g r) = y r :=
  invariant_orbit_fixed σ x y (fun r hr => h ⟨r,hr⟩)

end Q473Plus.Cad
