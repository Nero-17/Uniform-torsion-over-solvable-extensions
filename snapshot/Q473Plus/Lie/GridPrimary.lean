import Q473Plus.Lie.PrimitiveGrid
import Q473Plus.Lie.PrincipalTwo
import Q473Plus.Lie.LocalExistence
import Q473Plus.Exact.ActualImage
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix Q473Plus.Exact Q473Plus.Exact.Words
open Q473.Main Q473.DepthBridge Q473.PrimeBridge Q473.Variety
variable {p genus d₀ : ℕ} [Fact p.Prime]
set_option maxHeartbeats 800000 in
theorem grid_primary (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
    (C : ℕ → ℕ → ℕ) (D₀ h : ℕ) (ref : FreeLieReferences p)
    (E : ∀ i : Member genus d₀, LayerCoordinates p (Fin (2*genus)) i.variety.Points)
    (S : Member genus d₀ → Set (Mat (2*genus) p))
    (sand : ∀ i, ∀ r, 1 ≤ r → r ≤ (2*genus) → Nearby.Sandwich (S i)
      (principalTwo p (2*genus) (LayerCoordinates.representation (Gal i.K) (E i)).range)
      (p : ℤ_[p]) (primaryDepth C D₀ genus d₀ p)
      (Nat.log p (C (2*genus^2) (d₀*p^(2*(2*genus)^2)))) r)
    (frame : ∀ i, ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ (2*genus) →
      ∀ O : LocalIntegers p L, Nonempty (Nearby.SplitFrame O (S i) (Nat.log p D₀))) :
    Primary genus d₀ p h (primaryExponent theory mb C D₀ genus d₀ h p) := by
  intro i k x hfix hk
  let ρ := LayerCoordinates.representation (Gal i.K) (E i)
  let U := principalTwo p (2*genus) ρ.range
  refine primary_nsmul_eq_zero_of_fixed_level_bound (Fact.out : p.Prime)
    (Subgroup.derivedSeries (Gal i.K) h) (killedBy i.variety.Points p) (fun _ _ _ hx => hx)
    (fun n hn => ((E i).coord n hn).toAddMonoidHom) (fun n hn => ((E i).coord n hn).injective)
    (fun n z v => ((ρ z).val.map (PadicInt.toZModPow n)).mulVec v)
    (LayerCoordinates.representation_apply (Gal i.K) (E i)) ?_ x hfix hk
  intro n hn v hv hf
  have inc : U ≤ ρ.range := inf_le_left
  obtain ⟨w,prim,fixed⟩ := primitive_fixed_grid U (h := h) hn v hv (by
    intro z hz
    have hm := Subgroup.map_derivedSeries_le_derivedSeries (Subgroup.inclusion inc) h
      (show Subgroup.inclusion inc z ∈ (Subgroup.derivedSeries U h).map (Subgroup.inclusion inc)
        from ⟨z,hz,rfl⟩)
    obtain ⟨a,ha,he⟩ := Subgroup.derivedSeries_le_map_derivedSeries ρ.rangeRestrict_surjective h hm
    have ez : ρ a = z.val := congrArg Subtype.val he
    rw [← ez]
    exact hf a ha)
  exact grid_matrix theory mb C D₀ w prim U (S i) (sand i)
    (fun L _ => local_existence p L) (frame i) ref (principalTwo_div p _ ρ.range) fixed
end Q473Plus.Lie.Grid.Model
