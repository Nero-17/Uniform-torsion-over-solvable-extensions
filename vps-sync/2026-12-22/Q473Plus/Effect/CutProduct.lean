import Q473Plus.Effect.CutCode
import Q473Plus.Effect.ProjectiveEquation

namespace Q473Plus.Effect.Payload
open Atlas

theorem cutProduct_rep {K S J : Type} [Field K] [Field S] [Algebra K S]
    {n l d : ℕ} {A : J → Subalgebra K S} {v : Fin n → S}
    {X : Fin l → FractionPair K n} {W : FractionPair K n}
    {H : Fin l → S × (∀ j, A j)} {s : S × (∀ j, A j)}
    (hx : ∀ i, representsFraction v (X i) (H i).1)
    (hw : representsFraction v W s.1) (C : (Fin d → Fin l) → K) :
    representsFraction v (FractionPair.mul W (cutCode X C)) (s * projectiveCut A H C).1 := by
  change representsFraction v _ (AlgHom.fst K S (∀ j, A j) (s * projectiveCut A H C))
  simp only [projectiveCut, map_mul, map_sum, map_smul, map_prod]
  exact FractionPair.mul_rep hw (cutCode_rep (H := fun i => (H i).1) hx C)

end Q473Plus.Effect.Payload

