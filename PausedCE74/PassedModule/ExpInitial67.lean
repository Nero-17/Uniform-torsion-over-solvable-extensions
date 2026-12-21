import ExpPull66
import ExpToSum65
import DerivedDetect66

namespace Q473Plus.Lie.Grid.Model
open NormedSpace Filter Topology Matrix
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {T : Type*}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    {G : Type*} [Group G]

theorem exp_initial67
    (ι : Matrix (Fin d) (Fin d) ℤ_[p] →+* T) (cont : Continuous ι)
    (inj : Function.Injective ι)
    (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) (D : ℕ → Subgroup G)
    (U : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) (cover : U ≤ (D 0).map τ)
    (X : Matrix (Fin d) (Fin d) ℤ_[p]) (g : U)
    (ex : ∀ k : ℕ, exp (ι ((p : ℤ_[p]) ^ k • X)) =
      ι (g ^ (p ^ (k + (2*d^2+12)))).val.val) :
    ∃ (Z : ℕ → Matrix (Fin d) (Fin d) ℤ_[p]) (r : ℕ → ℕ)
      (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ), Tendsto r atTop atTop ∧
      (∀ m, u m ∈ (D 0).map τ) ∧
      ∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ r m • (X + (p : ℤ_[p]) ^ m • Z m) := by
  letI : CompactSpace (Matrix (Fin d) (Fin d) ℤ_[p]) :=
    inferInstanceAs (CompactSpace (Fin d → Fin d → ℤ_[p]))
  let u := fun m : ℕ => (g ^ (p ^ (m+2+(2*d^2+12)))).val
  have hs : ∀ m : ℕ, HasSum (fun i : ℕ => (i.factorial : ℚ_[p])⁻¹ •
      (ι ((p : ℤ_[p]) ^ (m+2) • X)) ^ i) (exp (ι ((p : ℤ_[p]) ^ (m+2) • X))) := by
    intro m
    rw [Nat.add_comm m 2, pow_add, mul_smul]
    exact Q473Plus.Lie.exp_hasSum65 ι cont Padic.norm_p_lt_one _
  obtain ⟨Z, hZ, _⟩ := exp_initial_limits66 ι cont inj X u hs (fun m => ex (m+2))
  refine ⟨Z, fun m => m+2, u, ?_, ?_, hZ⟩
  · refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hm.trans (Nat.le_add_right m 2)
  · intro m
    exact cover (g ^ (p ^ (m+2+(2*d^2+12)))).property

theorem exp_detect67
    (ι : Matrix (Fin d) (Fin d) ℤ_[p] →+* T) (cont : Continuous ι)
    (inj : Function.Injective ι)
    (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) (D : ℕ → Subgroup G)
    (step : ∀ n, (⁅D n,D n⁆ : Subgroup G) ≤ D (n+1))
    (U : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ) (cover : U ≤ (D 0).map τ)
    (L : Set (Matrix (Fin d) (Fin d) ℤ_[p]))
    (ex : ∀ X ∈ L, ∃ g : U, ∀ k : ℕ, exp (ι ((p : ℤ_[p]) ^ k • X)) =
      ι (g ^ (p ^ (k + (2*d^2+12)))).val.val)
    (h : ℕ) (deep : ∀ X ∈ L, ∃ m : ℕ,
      (p : ℤ_[p]) ^ m • X ∈ Submodule.span ℤ_[p] (bracketWords24 L h))
    (none : ∀ x : Fin d → ℤ_[p], (∀ X ∈ L, X *ᵥ x = 0) → x = 0)
    (x : Fin d → ℤ_[p]) (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ H : Subgroup G, (D h).map τ ≤ H.map τ →
      ∀ k : ℕ, (∀ a : H, (τ a.val).val.map (PadicInt.toZModPow k) *ᵥ
        (fun j => PadicInt.toZModPow k (x j)) = (fun j => PadicInt.toZModPow k (x j))) →
        k < n := by
  refine derived_detect66 τ D step L ?_ h deep none x hx
  intro X hX
  obtain ⟨g, hg⟩ := ex X hX
  exact exp_initial67 ι cont inj τ D U cover X g hg

end Q473Plus.Lie.Grid.Model
