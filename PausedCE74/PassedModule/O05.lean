import M05
import J81
import J82
import L05

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
variable {K : Type} [Field K] {X : AbelianVariety K}

theorem o05_forward_integral_descent (u : ℕ) {H : Type} [AddCommGroup H] [Finite H]
    (α : H ≃+ ↥(division X.Points (3 ^ u)))
    (a b c d : ↥(division X.Points (3 ^ u)) →+ ↥(division X.Points (3 ^ u)))
    (ha : Function.LeftInverse b a) (hc : Function.LeftInverse d c)
    (A C : GroundMap X X) (p q : ℕ) (hp : Nat.Coprime p 3) (hq : Nat.Coprime q 3)
    (clearA : ∀ x, p • (a x).val = A.pts x.val)
    (clearC : ∀ x, q • (c x).val = C.pts x.val)
    (f : X.Points ≃+ X.Points)
    (marked : ∀ w, f (b (α w)).val = (d (α w)).val) :
    ∀ (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points (3 ^ u))),
      f (σ • x.val) = σ • f x.val := by
  letI : Finite ↥(division X.Points (3 ^ u)) := Finite.of_surjective α α.surjective
  refine m05_coprime_marked_descent u α a b c d ha hc A C p q hp hq ?_ ?_ f marked
  · intro x
    have h := (clearA (b x)).symm
    have hab : Function.RightInverse b a := by
      intro y
      obtain ⟨z, rfl⟩ := Finite.surjective_of_injective ha.injective y
      rw [ha z]
    rw [hab x] at h
    exact h
  · intro x
    have h := (clearC (d x)).symm
    have hcd : Function.RightInverse d c := by
      intro y
      obtain ⟨z, rfl⟩ := Finite.surjective_of_injective hc.injective y
      rw [hc z]
    rw [hcd x] at h
    exact h

end Q473Plus.Effect.RankTables
