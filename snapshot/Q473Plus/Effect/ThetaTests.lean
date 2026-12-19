import Q473Plus.Effect.ThetaTest
import Q473Plus.Effect.Atlas
namespace Q473Plus.Effect.Atlas
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r m : ℕ}

def thetaTests (one : R) (z : Fin m → Fin m → R) (a : Fin m → Fin r → Fin r → I) :
    Test R I :=
  matrixAll one fun i => matrixAll one fun j => thetaTest one (z i j) (a i) (a j)

theorem thetaTests_level (c : R → k) (one : R) (z : Fin m → Fin m → R)
    (a : Fin m → Fin r → Fin r → I) (x : I → Ω) (d : ℕ) (hr : 0 < r)
    (hz : ∀ i j, c (z i j) ^ level d = 1)
    (w : Fin m → Fin m → Ω) (hw : ∀ i j, w i j ^ level d = 1)
    (unit : ∀ i, IsUnit (Matrix.of fun l t => x (a i l t)))
    (comm : ∀ i j, (Matrix.of fun l t => x (a i l t)) * (Matrix.of fun l t => x (a j l t)) =
      w i j ^ 2 • ((Matrix.of fun l t => x (a j l t)) * (Matrix.of fun l t => x (a i l t)))) :
    (thetaTests one z a).holds c x ↔ ∀ i j, w i j = algebraMap k Ω (c (z i j)) := by
  letI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have hn : Odd (level d) := (show Odd (3:ℕ) by decide).pow
  rw [thetaTests,matrixAll_spec]
  apply forall_congr'
  intro i
  rw [matrixAll_spec]
  exact forall_congr' fun j => thetaTest_pairing c one _ _ _ x hn (hz i j) _ (hw i j)
    ((unit j).mul (unit i)).ne_zero (comm i j)
end Q473Plus.Effect.Atlas
