import ImagePreimage55
import TateZero12
import DerivedCompact24
import InitialFamily50
namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem derived_detect66 (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (D : ℕ → Subgroup G) (step : ∀ n, (⁅D n,D n⁆ : Subgroup G) ≤ D (n+1))
    (L : Set (Matrix (Fin d) (Fin d) ℤ_[p]))
    (start : ∀ X ∈ L, ∃ (Z : ℕ → Matrix (Fin d) (Fin d) ℤ_[p]) (r : ℕ → ℕ)
      (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ), Tendsto r atTop atTop ∧
      (∀ m, u m ∈ (D 0).map τ) ∧
      ∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ r m • (X + (p : ℤ_[p]) ^ m • Z m))
    (h : ℕ) (deep : ∀ X ∈ L, ∃ m : ℕ,
      (p : ℤ_[p]) ^ m • X ∈ Submodule.span ℤ_[p] (bracketWords24 L h))
    (none : ∀ x : Fin d → ℤ_[p], (∀ X ∈ L, X *ᵥ x = 0) → x = 0)
    (x : Fin d → ℤ_[p]) (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ H : Subgroup G, (D h).map τ ≤ H.map τ →
      ∀ k : ℕ, (∀ a : H, (τ a.val).val.map (PadicInt.toZModPow k) *ᵥ
        (fun j => PadicInt.toZModPow k (x j)) = (fun j => PadicInt.toZModPow k (x j))) →
        k < n := by
  by_contra! unbounded
  apply hx
  apply image_preimage_zero55 τ D step L start h deep none x
  intro a
  funext j
  apply tateSeparated12
  intro n hn
  obtain ⟨H, cover, k, fixed, hnk⟩ := unbounded n hn
  have hd := dvd_trans (pow_dvd_pow (p : ℤ_[p]) hnk)
    (derived_image_fixed24 τ H ((D h).map τ) cover x fixed (τ a.val) a.property j)
  rw [Pi.sub_apply, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero] at hd
  exact hd

end Q473Plus.Lie.Grid.Model
