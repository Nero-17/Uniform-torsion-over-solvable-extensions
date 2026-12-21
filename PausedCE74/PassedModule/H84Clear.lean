import TateGeo134
import CMark
namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
variable {K : Type} [Field K] {X : AbelianVariety K}

theorem two_cleared_frames_1409 (u : ℕ) {H : Type} [AddCommGroup H]
    (α : H ≃+ ↥(division X.Points (3 ^ u)))
    (p q : ↥(division X.Points (3 ^ u)) ≃+ ↥(division X.Points (3 ^ u)))
    (a b : GroundMap X X) (d e k l : ℕ)
    (invp : ∃ t : ℕ, k * d = 1 + t * 3 ^ u)
    (invq : ∃ t : ℕ, l * e = 1 + t * 3 ^ u)
    (clearp : ∀ x, d • (p x).val = a.pts x.val)
    (clearq : ∀ x, e • (q x).val = b.pts x.val)
    (f : X.Points ≃+ X.Points)
    (marked : ∀ w, f (p (α w)).val = (q (α w)).val) :
    ∀ (σ : Field.absoluteGaloisGroup K) (x : ↥(division X.Points (3 ^ u))),
      f (σ • x.val) = σ • f x.val :=
  cMark_level_descent (3 ^ u) α p q
    (cleared_action134 p a d k invp clearp)
    (cleared_action134 q b e l invq clearq) f marked
end Q473Plus.Effect.RankTables
