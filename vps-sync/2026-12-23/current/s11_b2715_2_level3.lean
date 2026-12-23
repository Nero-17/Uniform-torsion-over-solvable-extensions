import Mathlib

noncomputable section
namespace Q473.LevelThree2715

variable {G : Type*} [Group G] {n : ℕ}
  (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ)

def reduction : G →* Matrix.GeneralLinearGroup (Fin n) (ZMod 3) :=
  (Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3))).comp ρ

def levelThree : Subgroup G := (reduction ρ).ker

theorem normal : (levelThree ρ).Normal := by
  unfold levelThree
  infer_instance

theorem finiteIndex : (levelThree ρ).FiniteIndex := by
  unfold levelThree
  infer_instance

theorem mem_iff (g : G) :
    g ∈ levelThree ρ ↔ ∀ i j : Fin n,
      ((ρ g i j : ℤ) : ZMod 3) = (1 : Matrix (Fin n) (Fin n) (ZMod 3)) i j := by
  change reduction ρ g = 1 ↔ _
  constructor
  · intro h i j
    exact congrArg (fun A : Matrix.GeneralLinearGroup (Fin n) (ZMod 3) =>
      A.val i j) h
  · intro h
    apply Units.ext
    exact Matrix.ext h

end Q473.LevelThree2715
