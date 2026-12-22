import Q473Plus.Lie.GridDisk
import Q473Plus.Lie.GridContinuous
import Q473Plus.Lie.StrictExp
import Q473Plus.Lie.GridSurjective
namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace Q473Plus.Exact
theorem grid_log_exists {p m : ℕ} [Fact p.Prime] {T : Type} [NormedRing T]
    [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    (ι : Mat m p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat m p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
      (expSeries ℚ_[p] T).radius)
    (U : Subgroup (Mat m p)ˣ)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a) :
    ∃ X : U → Mat m p, Continuous X ∧ (∀ g, ∃ a, X g = (p : ℤ_[p])^2 • a) ∧
      ∀ g, exp (ι (X g)) = ι g.val.val := by
  let : CompactSpace (Mat m p) := inferInstanceAs (CompactSpace (Fin m → Fin m → ℤ_[p]))
  apply logGrid_continuous ι cont inj small U
  intro g
  apply grid_surjective ι cont small _ _ (level g)
  intro n x y hx hy h
  apply strict_exp_difference ι cont n x y hx hy h
  · obtain ⟨a,rfl⟩ := hx
    exact small a
  · obtain ⟨a,rfl⟩ := hy
    exact small a
theorem grid_from_level {p genus d₀ : ℕ} [Fact p.Prime] {T H : Type}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    [FiniteDimensional ℚ_[p] T] [Algebra ℚ T]
    [Group H]
    (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
    (ι : Mat (2*genus) p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat (2*genus) p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
        (expSeries ℚ_[p] T).radius)
    (C : ℕ → ℕ → ℕ) (D₀ : ℕ)
    (v : Fin (2*genus) → ℤ_[p]) (prim : ∃ i, ¬ (p : ℤ_[p]) ∣ v i)
    (π : (Mat (2*genus) p)ˣ →* H) (U D : Subgroup (Mat (2*genus) p)ˣ) (sub : U ≤ D)
    (dev : ∀ u : (Mat (2*genus) p)ˣ, (∃ z : Mat (2*genus) p, (u : Mat (2*genus) p)-1 = (p : ℤ_[p])^2 • z) → u ∈ D)
    (red : ∀ u g : (Mat (2*genus) p)ˣ, (∃ z : Mat (2*genus) p, (u : Mat (2*genus) p)-(g : Mat (2*genus) p) =
      (p : ℤ_[p])^(primaryDepth C D₀ genus d₀ p) • z) → π u = π g)
    (E : T →+* Module.End (AlgebraicClosure ℚ_[p]) (Fin (2*genus) → (AlgebraicClosure ℚ_[p])))
    (scalar : ∀ z : ℚ_[p], E (algebraMap ℚ_[p] T z) =
      algebraMap (AlgebraicClosure ℚ_[p]) (Module.End (AlgebraicClosure ℚ_[p]) (Fin (2*genus) → (AlgebraicClosure ℚ_[p]))) (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p]) z))
    (compat : ∀ X w, E (ι X) w = X.map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ w)
    (S : Set (Mat (2*genus) p))
    (red' : ∀ u v : (Mat (2*genus) p)ˣ, π u = π v → ∀ i k, (p : ℤ_[p])^(primaryDepth C D₀ genus d₀ p) ∣ u.val i k - v.val i k)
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
    k ≤ primaryExponent theory mb C D₀ genus d₀ h p := by
  obtain ⟨X,contX,deep,expX⟩ := grid_log_exists ι cont inj small U level
  exact grid_primary_disk theory mb ι cont inj small C D₀ v prim π U D sub dev red
    E scalar compat S red' sand integers frame rowMap coord bound ref X contX deep expX level
    (Words.matrixBracket ℤ_[p] _) (fun _ _ => rfl) fixed
end Q473Plus.Lie.Grid.Model
