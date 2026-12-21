import Mathlib

namespace Q473Plus.Lie.Nearby

section
variable {R S : Type*} [CommRing R] [CommRing S] {n : Type*}
    [Fintype n] [DecidableEq n] (ι : R →+* S)

theorem matrixEmbedding66_injective (hi : Function.Injective ι) :
    Function.Injective (ι.mapMatrix : Matrix n n R →+* Matrix n n S) := by
  intro A B h
  ext i j
  exact hi (congrArg (fun X : Matrix n n S => X i j) h)

theorem matrixEmbedding66_continuous [TopologicalSpace R] [TopologicalSpace S]
    (hc : Continuous ι) :
    Continuous (ι.mapMatrix : Matrix n n R →+* Matrix n n S) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun X : Matrix n n R => ι (X i j))
  exact hc.comp (by fun_prop : Continuous (fun X : Matrix n n R => X i j))

end

variable (p d : ℕ) [Fact p.Prime]

noncomputable def qpMatrix66 : Matrix (Fin d) (Fin d) ℤ_[p] →+* Matrix (Fin d) (Fin d) ℚ_[p] :=
  (algebraMap ℤ_[p] ℚ_[p]).mapMatrix

theorem qpMatrix66_apply (X : Matrix (Fin d) (Fin d) ℤ_[p]) (i j : Fin d) :
    qpMatrix66 p d X i j = (X i j : ℚ_[p]) := rfl

theorem qpMatrix66_continuous : Continuous (qpMatrix66 p d) := by
  apply matrixEmbedding66_continuous
  change Continuous (fun x : ℤ_[p] => (x : ℚ_[p]))
  exact continuous_subtype_val

theorem qpMatrix66_injective : Function.Injective (qpMatrix66 p d) := by
  apply matrixEmbedding66_injective
  intro x y h
  exact Subtype.ext h

theorem qpMatrix66_bracket (X Y : Matrix (Fin d) (Fin d) ℤ_[p]) :
    qpMatrix66 p d (X * Y - Y * X) =
      qpMatrix66 p d X * qpMatrix66 p d Y - qpMatrix66 p d Y * qpMatrix66 p d X := by
  rw [map_sub, map_mul, map_mul]

theorem qpMatrix66_pow (X : Matrix (Fin d) (Fin d) ℤ_[p]) (n : ℕ) :
    qpMatrix66 p d (X ^ n) = qpMatrix66 p d X ^ n :=
  map_pow _ _ _

end Q473Plus.Lie.Nearby

