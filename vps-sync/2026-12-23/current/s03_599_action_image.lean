import s03_599_span
import s03_599_double

namespace Q473.Action599
open Submodule Q473.CE74.Double599
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℚ_[p]
local notation "Vec" => Fin 2 → ℚ_[p]

def scale (V : Type) [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    [IsScalarTower ℤ_[p] ℚ_[p] V] (k : ℚ_[p]) : V →ₗ[ℤ_[p]] V :=
  (k • (LinearMap.id : V →ₗ[ℚ_[p]] V)).restrictScalars ℤ_[p]

def br (M : Submodule ℤ_[p] Mat) :=
  span ℤ_[p] {z : Mat | ∃ x ∈ M, ∃ y ∈ M, ⁅x,y⁆ = z}

def Act (M : Submodule ℤ_[p] Mat) (L : Submodule ℤ_[p] Vec) :=
  span ℤ_[p] {w : Vec | ∃ X ∈ M, ∃ v ∈ L, X.mulVec v = w}

lemma act_scale (M : Submodule ℤ_[p] Mat) (L : Submodule ℤ_[p] Vec) (k : ℚ_[p]) :
    Act (M.map (scale Mat k)) L = (Act M L).map (scale Vec k) := by
  unfold Act
  rw [Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, v, hv, rfl⟩
    exact ⟨X.mulVec v, ⟨X, hX, v, hv, rfl⟩, (Matrix.smul_mulVec k X v).symm⟩
  · rintro ⟨_, ⟨X, hX, v, hv, rfl⟩, rfl⟩
    exact ⟨scale Mat k X, ⟨X, hX, rfl⟩, v, hv, Matrix.smul_mulVec k X v⟩

def lattice (B : Matrix (Fin 3) (Fin 3) ℚ_[p]) : Submodule ℤ_[p] Mat :=
  span ℤ_[p] ({col B 0, col B 1, col B 2} : Set Mat)

lemma br_three (a b c : Mat) :
    br (span ℤ_[p] ({a,b,c} : Set Mat)) =
      span ℤ_[p] ({bracket b c, bracket c a, bracket a b} : Set Mat) :=
  Q473.Cyclic599.cyclic_span (p := p) a b c

theorem action_image (B : Matrix (Fin 3) (Fin 3) ℚ_[p]) (hB : B.det ≠ 0)
    (L : Submodule ℤ_[p] Vec) (w : Vec) :
    w ∈ Act (br (br (lattice B))) L ↔
      ∃ v ∈ Act (lattice B) L, ((-4 : ℚ_[p]) * B.det) • v = w := by
  obtain ⟨_, h0, h1, h2⟩ := cyclic_twice B hB
  have hm : br (br (lattice B)) =
      (lattice B).map (scale Mat ((-4 : ℚ_[p]) * B.det)) := by
    unfold lattice
    rw [br_three, br_three, h0, h1, h2, Submodule.map_span,
      Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    <;> rfl
  rw [hm, act_scale]
  rfl

end
end Q473.Action599
