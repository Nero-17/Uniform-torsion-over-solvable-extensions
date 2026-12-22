import HilbertLocal

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y : Scheme.{0}} {p : X ⟶ Spec (.of K)} {q : Y ⟶ Spec (.of K)}

/-- Use exactly the isomorphism produced by the atlas test on every extension. -/
noncomputable def hilbertPointEquiv (g : X ⟶ Y) [IsIso g] (hg : g ≫ q = p)
    (L : Type) [Field L] [Algebra K L] : markedPoints p L ≃ markedPoints q L where
  toFun x := ⟨x.val ≫ g, by rw [Category.assoc,hg,x.property]⟩
  invFun y := ⟨y.val ≫ inv g, by
    rw [Category.assoc, ← hg, IsIso.inv_hom_id_assoc,y.property]⟩
  left_inv x := Subtype.ext (show (x.val ≫ g) ≫ inv g = x.val by simp)
  right_inv y := Subtype.ext (show (y.val ≫ inv g) ≫ g = y.val by simp)

theorem hilbert_points_bound (g : X ⟶ Y) [IsIso g] (hg : g ≫ q = p)
    {m : ℕ} (count : Finite (markedPoints p L) ∧ Nat.card (markedPoints p L) ≤ m) :
    Finite (markedPoints q L) ∧ Nat.card (markedPoints q L) ≤ m := by
  have eq := hilbertPointEquiv g hg L
  letI := count.1
  exact ⟨Finite.of_surjective eq eq.surjective,(Nat.card_congr eq).symm.le.trans count.2⟩

end Q473Plus.Effect.Payload
