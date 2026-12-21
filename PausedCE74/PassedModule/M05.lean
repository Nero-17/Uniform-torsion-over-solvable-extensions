import J81
import J82
import L05

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
variable {K : Type} [Field K] {X : AbelianVariety K}

theorem m05_cleared_forward (u : ℕ) [Finite ↥(division X.Points (3 ^ u))]
    (a b : ↥(division X.Points (3 ^ u)) →+ ↥(division X.Points (3 ^ u)))
    (ha : Function.LeftInverse b a) (A : GroundMap X X)
    (p : ℕ) (hp : Nat.Coprime p 3)
    (comp : ∀ x, A.pts (b x).val = p • x.val) :
    ∀ (σ : Field.absoluteGaloisGroup K) (x y : ↥(division X.Points (3 ^ u))),
      σ • x.val = y.val → σ • (a x).val = (a y).val := by
  obtain ⟨k, t, ht⟩ := Audit.G82.coprime_inverse_three_pow p u hp
  exact inverse_action_82 (k05_level_equiv a b ha).symm A p k ⟨t, ht⟩ comp

theorem m05_coprime_marked_descent (u : ℕ) {H : Type} [AddCommGroup H] [Finite H]
    (α : H ≃+ ↥(division X.Points (3 ^ u)))
    (a b c d : ↥(division X.Points (3 ^ u)) →+ ↥(division X.Points (3 ^ u)))
    (ha : Function.LeftInverse b a) (hc : Function.LeftInverse d c)
    (A C : GroundMap X X) (p q : ℕ) (hp : Nat.Coprime p 3) (hq : Nat.Coprime q 3)
    (compA : ∀ x, A.pts (b x).val = p • x.val)
    (compC : ∀ x, C.pts (d x).val = q • x.val)
    (f : X.Points ≃+ X.Points)
    (marked : ∀ w, f (b (α w)).val = (d (α w)).val) :
    ∀ (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points (3 ^ u))),
      f (σ • x.val) = σ • f x.val := by
  letI : Finite ↥(division X.Points (3 ^ u)) := Finite.of_surjective α α.surjective
  exact l05_marked_level_descent (X := X) (3 ^ u) α a b c d ha hc
    (m05_cleared_forward u a b ha A p hp compA)
    (m05_cleared_forward u c d hc C q hq compC) f marked

end Q473Plus.Effect.RankTables
