import ExactJoinLie19GridFromLevel
import Q473Plus.Lie.GridReduction
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace Q473Plus.Exact
theorem greenberg_grid_reduction {p genus d₀ : ℕ} [Fact p.Prime] {T : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    (theory : ∀ r, Decomposition r)
    (ι : Mat (2*genus) p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat (2*genus) p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    (C : ℕ → ℕ → ℕ) (D₀ : ℕ)
    (v : Fin (2*genus) → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (U : Subgroup (Mat (2*genus) p)ˣ)
    (E : T →+* Module.End (AlgebraicClosure ℚ_[p]) (Fin (2*genus) → (AlgebraicClosure ℚ_[p])))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap (AlgebraicClosure ℚ_[p]) (Module.End (AlgebraicClosure ℚ_[p]) (Fin (2*genus) → (AlgebraicClosure ℚ_[p]))) (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) z))
    (compat : ∀ X w, E (ι X) w = X.map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ w)
    (S : Set (Mat (2*genus) p))
    (sand : ∀ r, 1 ≤ r → r ≤ (2*genus) → Nearby.Sandwich S U (p : ℤ_[p]) (primaryDepth C D₀ genus d₀ p)
      (Nat.log p (C (2*genus^2) (d₀*p^(2*(2*genus)^2)))) r)
    (integers : ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Nonempty (LocalIntegers p L))
    (frame : ∀ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L → Module.finrank ℚ_[p] L ≤ (2*genus) →
      ∀ O : LocalIntegers p L, Nonempty (Nearby.SplitFrame O S (Nat.log p D₀)))
    {h k : ℕ} (rowMap : Fin (2*genus) → T →L[ℚ_[p]] ℚ_[p])
    (coord : ∀ j b, rowMap j (ι b) = ((b *ᵥ v) j : ℚ_[p]))
    [Module ℤ_[p] T] [IsScalarTower ℤ_[p] ℚ_[p] T] [Module.IsTorsionFree ℤ_[p] T]
    [ContinuousSMul ℤ_[p] T] [IsUltrametricDist T]
    (bound : ∀ b : Mat (2*genus) p, ‖ι ((p : ℤ_[p])^2 • b)‖ ≤ ((p : ℝ)⁻¹)^2)
    (ref : FreeLieReferences p)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a)
    (fixed : ∀ g ∈ Subgroup.derivedSeries U h,
      ∀ j, (p : ℤ_[p])^k ∣ ((g.val.val *ᵥ v - v) j)) :
    k ≤ greenbergPrimaryExponent theory C D₀ genus d₀ h p := by
  let n := primaryDepth C D₀ genus d₀ p
  let f := PadicInt.toZModPow (p := p) n
  let π := Units.map (f.mapMatrix (m := Fin (2*genus))).toMonoidHom
  have iff (u g : (Mat (2*genus) p)ˣ) :
      π u = π g ↔ ∀ i k, (p : ℤ_[p])^n ∣ u.val i k - g.val i k := by
    rw [Units.ext_iff,← Matrix.ext_iff]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro k
    change f (u.val i k) = f (g.val i k) ↔ _
    rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker]
    unfold f
    rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
  refine greenberg_grid_from_level theory ι cont inj small C D₀ v prim π U ⊤ le_top
    (fun _ _ => Subgroup.mem_top _) ?_ E scalar compat S (fun u g => (iff u g).mp)
    sand integers frame rowMap coord bound ref level fixed
  rintro u g ⟨z,e⟩
  apply (iff u g).mpr
  intro i k
  exact ⟨z i k,congrArg (fun A => A i k) e⟩
end Q473Plus.Lie.Grid.Model

