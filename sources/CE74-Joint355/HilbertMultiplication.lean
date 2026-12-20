import HilbertGroupLaws

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

variable {X S T : Scheme.{0}} {h : X ⟶ S} {b : T ⟶ S}
    (a : pullback h h ⟶ X) (ha : a ≫ h = pullback.fst h h ≫ h)
    (e : S ⟶ X) (he : e ≫ h = 𝟙 S)

def multiple (x : Point h b) : ℕ → Point h b
  | 0 => unitPoint e he b
  | n+1 => sum a ha (multiple x n) x

def multiplication (n : ℕ) : Point h h :=
  multiple a ha e he ⟨𝟙 X,Category.id_comp h⟩ n

theorem multiplication_apply (n : ℕ) (x : Point h b) :
    x.val ≫ (multiplication a ha e he n).val = (multiple a ha e he x n).val := by
  induction n with
  | zero =>
    change x.val ≫ h ≫ e = b ≫ e
    rw [← Category.assoc,x.property]
  | succ n ih =>
    simp only [multiplication,multiple,sum] at ih ⊢
    rw [← Category.assoc]
    apply congrArg (fun u => u ≫ a)
    apply pullback.hom_ext
    · simp only [Category.assoc,pullback.lift_fst,ih]
    · simp only [Category.assoc,pullback.lift_snd,Category.comp_id]

end
end Q473Plus.Effect.Payload.HilbertGroup
