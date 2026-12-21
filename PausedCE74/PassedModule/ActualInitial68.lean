import LogsActual
import ExpInitial67
import ExpPower68

namespace Q473Plus.Lie.Grid.Model
open Greenberg Matrix NormedSpace Filter Topology
variable {p d : ℕ} [Fact p.Prime] {T : Type}
  [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
  (ι : Mat d p →+* T) (U : Subgroup (Mat d p)ˣ)

def actualGenerators68 : Set (Mat d p) :=
  {Y | ∃ g ∈ U, ∃ a : Mat d p,
    Y = (p : ℤ_[p])^(2*d^2+12) • ((p : ℤ_[p])^2 • a) ∧
    exp (ι ((p : ℤ_[p])^2 • a)) = ι (g : Mat d p)}

theorem actualGenerators_span68 :
    Submodule.span ℤ_[p] (actualGenerators68 ι U) = actualLogLattice ι U := rfl

theorem actualGenerators_power68 (cont : Continuous ι) :
    ∀ X ∈ actualGenerators68 ι U, ∃ g : U, ∀ k : ℕ,
      exp (ι ((p : ℤ_[p]) ^ k • X)) = ι (g ^ (p ^ (k + (2*d^2+12)))).val.val := by
  letI : CompactSpace (Mat d p) :=
    inferInstanceAs (CompactSpace (Fin d → Fin d → ℤ_[p]))
  rintro X ⟨g, hg, a, rfl, ha⟩
  refine ⟨⟨g,hg⟩, ?_⟩
  intro k
  rw [smul_smul, ← pow_add]
  have h0 : exp (ι ((p : ℤ_[p]) ^ 2 • a)) =
      ι (((⟨g,hg⟩ : U) ^ (p ^ (0 : ℕ))).val.val) := by
    rw [pow_zero, pow_one]
    exact ha
  simpa only [Nat.add_zero] using
    Q473Plus.Lie.exp_power68 ι cont ((p : ℤ_[p]) ^ 2 • a) ⟨a,rfl⟩
      (⟨g,hg⟩ : U) 0 h0 (k + (2*d^2+12))

theorem actual_initial68 {G : Type*} [Group G] (cont : Continuous ι)
    (inj : Function.Injective ι) (τ : G →* (Mat d p)ˣ) (D : ℕ → Subgroup G)
    (cover : U ≤ (D 0).map τ) :
    ∀ X ∈ actualGenerators68 ι U,
      ∃ (Z : ℕ → Mat d p) (r : ℕ → ℕ) (u : ℕ → (Mat d p)ˣ),
      Tendsto r atTop atTop ∧ (∀ m, u m ∈ (D 0).map τ) ∧
      ∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ r m • (X + (p : ℤ_[p]) ^ m • Z m) := by
  intro X hX
  obtain ⟨g, hg⟩ := actualGenerators_power68 ι U cont X hX
  exact exp_initial67 ι cont inj τ D U cover X g hg

end Q473Plus.Lie.Grid.Model
