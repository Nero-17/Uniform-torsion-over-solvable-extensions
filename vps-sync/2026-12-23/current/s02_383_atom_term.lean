import Q473Plus.Exact.AtomProject
import Q473Plus.Exact.DynkinLetters

namespace Q473Plus.Exact
open Q473Plus.Lie

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem DynkinTerm.natural383 {A : Type*} [AddCommGroup A]
    [Module ℚ_[p] A] [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    (t : DynkinTerm n) (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (f : A →ₗ[ℚ_[p]] A) (hf : ∀ u v, f (B u v) = B (f u) (f v))
    (x y : A) :
    f (t.value B x y) = t.value B (f x) (f y) := by
  have letter (l : DynkinLetter) :
      f (l.eval x y) = l.eval (f x) (f y) := by
    cases l <;> simp [DynkinLetter.eval]
  have word (u v : A) (ls : List DynkinLetter) :
      f (nested B u v (ls.map (DynkinLetter.eval x y))) =
        nested B (f u) (f v) (ls.map (DynkinLetter.eval (f x) (f y))) := by
    induction ls with
    | nil => exact hf u v
    | cons z zs ih =>
      simp only [List.map_cons, nested, hf, letter, ih]
  unfold DynkinTerm.value
  rw [map_smul, word, letter, letter]

theorem atomProj_bracket383 {K A : Type*} [Field K] [LieRing A]
    [LieAlgebra K A] [LieAlgebra.IsSemisimple K A]
    (i : SimpleIndex K A) (x y : A) :
    atomProj i ⁅x,y⁆ = ⁅atomProj i x,atomProj i y⁆ := by
  have mem : atomProj i ⁅x,y⁆ ∈ i.val :=
    (i.val.toSubmodule.projectionOnto _ (atom_compl i) ⁅x,y⁆).property
  calc
    _ = atomProj i (atomProj i ⁅x,y⁆) := (atom_left i mem).symm
    _ = _ := by
      symm
      rw [← atom_ad, ← lie_skew, ← atom_ad, ← map_neg, lie_skew]

theorem DynkinTerm.atomProj_value383 {A : Type*} [LieRing A]
    [LieAlgebra ℚ_[p] A] [LieAlgebra.IsSemisimple ℚ_[p] A]
    [Module ℤ_[p] A] [IsScalarTower ℤ_[p] ℚ_[p] A]
    (t : DynkinTerm n) (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A)
    (hB : ∀ u v, B u v = ⁅u,v⁆) (i : SimpleIndex ℚ_[p] A) (x y : A) :
    atomProj i (t.value B x y) = t.value B (atomProj i x) (atomProj i y) := by
  refine t.natural383 B (atomProj i) ?_ x y
  intro u v
  rw [hB, hB, atomProj_bracket383]

end Q473Plus.Exact
