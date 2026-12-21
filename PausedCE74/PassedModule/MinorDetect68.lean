import DerivedDetect66
import TateZero12
import DerivedCompact24
import InitialFamily50
namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem minor_none68 (L : Set (Matrix (Fin d) (Fin d) ℤ_[p]))
    (A : Fin d → Matrix (Fin d) (Fin d) ℤ_[p]) (r : Fin d → Fin d)
    (mem : ∀ i, A i ∈ L)
    (nz : (Matrix.of fun i j => A i (r i) j).det ≠ 0)
    (x : Fin d → ℤ_[p]) (ann : ∀ X ∈ L, X *ᵥ x = 0) : x = 0 := by
  let M : Matrix (Fin d) (Fin d) ℤ_[p] := Matrix.of fun i j => A i (r i) j
  have zero : M *ᵥ x = 0 := by
    funext i
    exact congrFun (ann (A i) (mem i)) (r i)
  have h := congrArg (fun v => M.adjugate *ᵥ v) zero
  change M.adjugate *ᵥ (M *ᵥ x) = M.adjugate *ᵥ 0 at h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_zero] at h
  funext i
  have hi : M.det * x i = 0 := congrFun h i
  exact (mul_eq_zero.mp hi).resolve_left nz

theorem minor_detect68 (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (D : ℕ → Subgroup G) (step : ∀ n, (⁅D n,D n⁆ : Subgroup G) ≤ D (n+1))
    (L : Set (Matrix (Fin d) (Fin d) ℤ_[p]))
    (start : ∀ X ∈ L, ∃ (Z : ℕ → Matrix (Fin d) (Fin d) ℤ_[p]) (r : ℕ → ℕ)
      (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ), Tendsto r atTop atTop ∧
      (∀ m, u m ∈ (D 0).map τ) ∧
      ∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ r m • (X + (p : ℤ_[p]) ^ m • Z m))
    (h : ℕ) (deep : ∀ X ∈ L, ∃ m : ℕ,
      (p : ℤ_[p]) ^ m • X ∈ Submodule.span ℤ_[p] (bracketWords24 L h))
    (A : Fin d → Matrix (Fin d) (Fin d) ℤ_[p]) (r : Fin d → Fin d)
    (mem : ∀ i, A i ∈ L)
    (nz : (Matrix.of fun i j => A i (r i) j).det ≠ 0)
    (x : Fin d → ℤ_[p]) (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ H : Subgroup G, (D h).map τ ≤ H.map τ →
      ∀ k : ℕ, (∀ a : H, (τ a.val).val.map (PadicInt.toZModPow k) *ᵥ
        (fun j => PadicInt.toZModPow k (x j)) = (fun j => PadicInt.toZModPow k (x j))) →
        k < n := by
  exact derived_detect66 τ D step L start h deep (minor_none68 L A r mem nz) x hx

end Q473Plus.Lie.Grid.Model
