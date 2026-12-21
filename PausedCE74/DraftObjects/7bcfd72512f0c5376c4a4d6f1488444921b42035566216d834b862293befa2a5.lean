import IntegralMinor90
namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {H W : Type} [AddCommGroup H] [AddCommGroup W] [Module ℤ_[p] W]

theorem basis_minor_same94
    (E : Module.Basis (Fin d) ℤ H) (B : Module.Basis (Fin d) ℤ_[p] W)
    (i : H →ₗ[ℤ] W) (base : ∀ a, i (E a) = B a)
    (u : Module.End ℤ H) (v : Module.End ℤ_[p] W)
    (act : ∀ x, v (i x) = i (u x)) :
    LinearMap.toMatrix B B v =
      (Int.castRingHom ℤ_[p]).mapMatrix (LinearMap.toMatrix E E u) := by
  change LinearMap.toMatrix B B v =
    (LinearMap.toMatrix E E u).map (Int.castRingHom ℤ_[p])
  ext a b
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  rw [← base b, act]
  have expand : i (u (E b)) = ∑ s, E.repr (u (E b)) s • B s := by
    simpa only [map_sum, map_smul, base] using
      (congrArg i (E.sum_repr (u (E b)))).symm
  rw [expand]
  change B.coord a (∑ s, E.repr (u (E b)) s • B s) = _
  rw [map_sum]
  simp [map_zsmul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, zsmul_eq_mul]

theorem basis_detect94 (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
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
    (E : Module.Basis (Fin d) ℤ H) (B : Module.Basis (Fin d) ℤ_[p] W)
    (i : H →ₗ[ℤ] W) (base : ∀ a, i (E a) = B a)
    (u : ι → Module.End ℤ H) (v : ι → Module.End ℤ_[p] W)
    (act : ∀ j x, v j (i x) = i (u j x))
    (coord : ∀ j, r j = LinearMap.toMatrix B B (v j))
    (nz : ((Int.castRingHom ℚ).mapMatrix
      (Matrix.of fun i j => LinearMap.toMatrix E E (u (pick i)) (row i) j)).det ≠ 0)
    (x : Fin d → ℤ_[p]) (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ H : Subgroup G, (D h).map τ ≤ H.map τ →
      ∀ k : ℕ, (∀ a : H, (τ a.val).val.map (PadicInt.toZModPow k) *ᵥ
        (fun j => PadicInt.toZModPow k (x j)) = (fun j => PadicInt.toZModPow k (x j))) →
        k < n := by
  refine integral_detect90 τ D step r start c coeff rep h pick row
    (fun j => LinearMap.toMatrix E E (u j)) ?_ nz x hx
  intro j
  exact (coord j).trans (basis_minor_same94 E B i base (u j) (v j) (act j))

end Q473Plus.Lie.Grid.Model
