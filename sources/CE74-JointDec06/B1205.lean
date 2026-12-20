import HilbertReal24MarkRead

namespace Q473Plus.Effect.Payload

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

theorem hilbert_mark_commutator_readback
    {L : Type} [Field L] {n r m N : ℕ} [NeZero N]
    (S : Set (Fin r → L)) [AddCommGroup S]
    (x : Fin n → L) (mark : Fin (m+m) → Fin r → Fin n)
    (A : Fin (m+m) → Fin r → Fin r → Fin n)
    (U : Fin (m+m) → (Matrix (Fin r) (Fin r) L)ˣ)
    (entries : ∀ i, (U i).val = Matrix.of fun a c => x (A i a c))
    (ζ : L) (w : torsionPoints N S →+ torsionPoints N S →+ ZMod N)
    (pairing : ∀ b : Fin (m+m) → torsionPoints N S, (∀ i, x ∘ mark i = (b i).val.val) →
      ∀ i j, (U i * U j * (U i)⁻¹ * (U j)⁻¹).val =
        (ζ ^ (w (b i) (b j)).val)^2 • (1 : Matrix (Fin r) (Fin r) L)) :
    (∀ i, (U i).inv * (Matrix.of fun a c => x (A i a c)) = 1) ∧
    (∀ b : Fin (m+m) → torsionPoints N S, (∀ i, x ∘ mark i = (b i).val.val) →
      ∀ i j, (Matrix.of fun a c => x (A i a c)) * (Matrix.of fun a c => x (A j a c)) =
        (ζ ^ (w (b i) (b j)).val)^2 •
        ((Matrix.of fun a c => x (A j a c)) * (Matrix.of fun a c => x (A i a c)))) := by
  constructor
  · intro i
    rw [← entries i]
    exact (U i).inv_val
  intro b hb i j
  rw [← entries i, ← entries j]
  have cancel : (U i * U j * (U i)⁻¹ * (U j)⁻¹) * (U j * U i) = U i * U j := by
    simp [mul_assoc]
  calc
    (U i).val * (U j).val = ((U i * U j * (U i)⁻¹ * (U j)⁻¹) * (U j * U i)).val :=
      congrArg Units.val cancel.symm
    _ = _ := by rw [Units.val_mul, pairing b hb i j, smul_mul_assoc, one_mul, Units.val_mul]

end Q473Plus.Effect.Payload
