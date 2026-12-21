import DerivedSpan67
import MinorDetect68
import BracketDepth50
import TateZero12
import DerivedCompact24
import InitialFamily50
namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem gen_detect69 (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (D : ℕ → Subgroup G) (step : ∀ n, (⁅D n,D n⁆ : Subgroup G) ≤ D (n+1))
    {ι : Type*} [Fintype ι] (r : ι → Matrix (Fin d) (Fin d) ℤ_[p])
    (start : ∀ X ∈ Set.range r, ∃ (Z : ℕ → Matrix (Fin d) (Fin d) ℤ_[p]) (r : ℕ → ℕ)
      (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ), Tendsto r atTop atTop ∧
      (∀ m, u m ∈ (D 0).map τ) ∧
      ∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ r m • (X + (p : ℤ_[p]) ^ m • Z m))
    (c : ℕ) (coeff : ι → ι → ι → ℤ_[p])
    (rep : ∀ i, (p : ℤ_[p]) ^ c • r i =
      ∑ j, ∑ k, coeff i j k • (r j * r k - r k * r j))
    (h : ℕ) (pick : Fin d → ι) (row : Fin d → Fin d)
    (nz : (Matrix.of fun i j => r (pick i) (row i) j).det ≠ 0)
    (x : Fin d → ℤ_[p]) (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ H : Subgroup G, (D h).map τ ≤ H.map τ →
      ∀ k : ℕ, (∀ a : H, (τ a.val).val.map (PadicInt.toZModPow k) *ᵥ
        (fun j => PadicInt.toZModPow k (x j)) = (fun j => PadicInt.toZModPow k (x j))) →
        k < n := by
  exact derived_span67 τ D step (Set.range r) start c (generator_base67 r c coeff rep) h
    (minor_none68 (Set.range r) (fun i => r (pick i)) row
      (fun i => ⟨pick i,rfl⟩) nz) x hx

end Q473Plus.Lie.Grid.Model
