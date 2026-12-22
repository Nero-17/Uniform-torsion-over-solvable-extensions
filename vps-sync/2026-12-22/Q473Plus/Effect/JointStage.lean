import Q473Plus.Effect.AffineZeroTest
namespace Q473Plus.Effect
open Matrix Filter
variable {K : Type} [Field K] [DecidableEq K] [Encodable K] {a : ℕ}
    {m n : ℕ → ℕ}

def jointStage (A : ∀ b, Matrix (Fin (m b)) (Fin a → Fin (n b)) K)
    (generated : ℕ → ℕ → Bool) (hg : ∀ᶠ b in atTop, ∃ k, generated b k = true)
    (hs : ∀ᶠ b in atTop, Function.Surjective (A b).mulVec) :
    Σ b : ℕ, {B : Matrix (Fin a → Fin (n b)) (Fin (m b)) K //
      (∃ k, generated b k = true) ∧ A b * B = 1} :=
  let check := fun c : ℕ × ℕ =>
    let b := c.1
    let cols := (Encodable.decode (α := Fin (m b) → (Fin a → Fin (n b)) → K) c.2.unpair.2).getD 0
    generated b c.2.unpair.1 && decide (A b * Matrix.of (fun i j => cols j i) = 1)
  have witness : ∃ c, check c = true := by
    obtain ⟨b,⟨k,hb⟩,s⟩ := (hg.and hs).exists
    let B := veroneseRight (A b) s
    refine ⟨(b,Nat.pair k (Encodable.encode (fun j i => B.val i j))),?_⟩
    simp only [check,Nat.unpair_pair,hb,Encodable.encodek,Option.getD_some,Bool.true_and,decide_eq_true_eq]
    exact B.property
  let hit := certificate Nat.unpair (fun ⟨x,y⟩ => ⟨Nat.pair x y,Nat.unpair_pair x y⟩) check witness
  let b := hit.val.1
  let cols := (Encodable.decode (α := Fin (m b) → (Fin a → Fin (n b)) → K) hit.val.2.unpair.2).getD 0
  ⟨b,Matrix.of (fun i j => cols j i),by
    have e := hit.property
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at e
    exact ⟨⟨_,e.1⟩,e.2⟩⟩

end Q473Plus.Effect
