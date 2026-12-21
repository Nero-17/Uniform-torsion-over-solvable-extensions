import DerivedDetect66
import BracketDepth50
import TateZero12
import DerivedCompact24
import InitialFamily50
namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem derived_span67 (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (D : ℕ → Subgroup G) (step : ∀ n, (⁅D n,D n⁆ : Subgroup G) ≤ D (n+1))
    (L : Set (Matrix (Fin d) (Fin d) ℤ_[p]))
    (start : ∀ X ∈ L, ∃ (Z : ℕ → Matrix (Fin d) (Fin d) ℤ_[p]) (r : ℕ → ℕ)
      (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ), Tendsto r atTop atTop ∧
      (∀ m, u m ∈ (D 0).map τ) ∧
      ∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ r m • (X + (p : ℤ_[p]) ^ m • Z m))
    (c : ℕ) (base : ∀ X ∈ L, (p : ℤ_[p]) ^ c • X ∈
      Submodule.span ℤ_[p] (bracketWords24 L 1)) (h : ℕ)
    (none : ∀ x : Fin d → ℤ_[p], (∀ X ∈ L, X *ᵥ x = 0) → x = 0)
    (x : Fin d → ℤ_[p]) (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ H : Subgroup G, (D h).map τ ≤ H.map τ →
      ∀ k : ℕ, (∀ a : H, (τ a.val).val.map (PadicInt.toZModPow k) *ᵥ
        (fun j => PadicInt.toZModPow k (x j)) = (fun j => PadicInt.toZModPow k (x j))) →
        k < n := by
  exact derived_detect66 τ D step L start h
    (fun X hX => ⟨bracketDepth50 c h, bracket_depth50 L c base h X hX⟩) none x hx

theorem generator_base67 {ι : Type*} [Fintype ι]
    (r : ι → Matrix (Fin d) (Fin d) ℤ_[p]) (c : ℕ)
    (coeff : ι → ι → ι → ℤ_[p])
    (rep : ∀ i, (p : ℤ_[p]) ^ c • r i =
      ∑ j, ∑ k, coeff i j k • (r j * r k - r k * r j)) :
    ∀ X ∈ Set.range r, (p : ℤ_[p]) ^ c • X ∈
      Submodule.span ℤ_[p] (bracketWords24 (Set.range r) 1) := by
  rintro X ⟨i,rfl⟩
  rw [rep i]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.sum_mem
  intro k _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨r j, ⟨j,rfl⟩, r k, ⟨k,rfl⟩, rfl⟩

end Q473Plus.Lie.Grid.Model
