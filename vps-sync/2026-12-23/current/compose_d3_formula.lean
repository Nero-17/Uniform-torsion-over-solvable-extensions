import ExactJoinFirst19Elliptic
import Q473Plus.Primary

namespace Q473Plus.Elliptic.Theta.FormulaD3
open Filter Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height

variable {d : ℕ} (i : Member 1 d)

def SpectrumAt (p : ℕ) : Prop :=
  ∃ (a : ℕ → Fin 2 → ℕ) (r : Fin 2 → ℚ) (b : Fin 2 → ℕ → ℚ),
    (∀ j, Monotone (a j)) ∧ (∀ k, Function.Periodic (b k) 2) ∧
    ∀ᶠ j in atTop, Nonempty (PrimaryTower i.variety p j ≃+ (∀ k, ZMod (p ^ a j k))) ∧
      ∀ k, (a j k : ℚ) = r k * 2^j + b k j

theorem s03_599 (analytic : GeometricUniformisation)
    (layerFin : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)))
    (p : ℕ) (hp : p.Prime) : SpectrumAt i p := by
  letI : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)) := layerFin
  letI : Fact p.Prime := ⟨hp⟩
  letI : ∀ n, Finite (PrimaryTower i.variety p n) := fun n => primaryFinite i.variety p n
  exact (elliptic (p := p) i.variety (actualCoordinates analytic p i)).1

theorem support_of_prime_points
    (huryn : Set.Finite {x : SolTorsion i.variety | (addOrderOf x).Prime}) :
    Set.Finite {p : ℕ | p.Prime ∧ ∃ x : SolTorsion i.variety, p ∣ addOrderOf x} := by
  apply (huryn.image addOrderOf).subset
  rintro p ⟨hp,x,hd⟩
  have hx : 0 < addOrderOf x := by
    obtain ⟨n, hn, he⟩ := x.property.2
    exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero
      (show n • x = 0 from Subtype.ext he)) hn
  obtain ⟨y, hy, hne⟩ := primeWitness hp hd hx
  have eq : addOrderOf y = p := by
    rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hy) with h | h
    · exact False.elim (hne (by simpa [h] using addOrderOf_nsmul_eq_zero y))
    · exact h
  exact ⟨y, show (addOrderOf y).Prime from eq.symm ▸ hp, eq⟩

theorem compose_d3_formula (analytic : GeometricUniformisation)
    (layerFin : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)))
    (huryn : Set.Finite {x : SolTorsion i.variety | (addOrderOf x).Prime}) :
    (∀ p : ℕ, p.Prime → SpectrumAt i p) ∧
    Two (fun h => Real.log (Nat.card (torsionOver i.variety (solvableLayer i.K h)))) := by
  have support := support_of_prime_points i huryn
  exact ⟨s03_599 i analytic layerFin, (elliptic_from_huryn analytic i layerFin support).1⟩

theorem s03_x607 (analytic : GeometricUniformisation)
    (layerFin : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)))
    (huryn : Set.Finite {x : SolTorsion i.variety | (addOrderOf x).Prime}) :
    Two (fun h => Real.log (Nat.card (torsionOver i.variety (solvableLayer i.K h)))) :=
  (compose_d3_formula i analytic layerFin huryn).2

end Q473Plus.Elliptic.Theta.FormulaD3
