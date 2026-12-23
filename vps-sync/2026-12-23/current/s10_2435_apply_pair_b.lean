import Mathlib

namespace Q473.LogCanonical2435

variable {I : Type*} {R : I → Type*} [∀ i, CommRing (R i)]
  {S : I → I → Type*} [∀ i j, CommRing (S i j)]
  {K : Type*} [Field K]
  (l : ∀ i j, R i →+* S i j) (r : ∀ i j, R j →+* S i j)

def Sections (t : ∀ i j, (S i j)ˣ) :=
  {x : ∀ i, R i // ∀ i j, l i j (x i) = (t i j).val * r i j (x j)}

def onSections (a b : ∀ i j, (S i j)ˣ) (u : ∀ i, (R i)ˣ)
    (h : ∀ i j, l i j (u i) * (a i j).val = (b i j).val * r i j (u j))
    (x : Sections l r a) : Sections l r b :=
  ⟨fun i => (u i).val * x.val i, by
    intro i j
    rw [map_mul, x.property i j, ← mul_assoc, h i j, mul_assoc, map_mul]⟩

theorem glueFrames (generic : ∀ i j, S i j →+* K)
    (inj : ∀ i j, Function.Injective (generic i j))
    (a b : ∀ i j, (S i j)ˣ) (u : ∀ i, (R i)ˣ)
    (agree : ∀ i j, generic i j (l i j (u i) * (a i j).val) =
      generic i j ((b i j).val * r i j (u j))) :
    ∃! e : Sections l r a ≃ Sections l r b,
      ∀ x i, (e x).val i = (u i).val * x.val i := by
  have h := fun i j => inj i j (agree i j)
  have g : ∀ i j, l i j (↑((u i)⁻¹) : R i) * (b i j).val =
      (a i j).val * r i j (↑((u j)⁻¹) : R j) := by
    intro i j
    calc
      _ = l i j (↑((u i)⁻¹) : R i) * ((b i j).val * r i j (u j)) *
          r i j (↑((u j)⁻¹) : R j) := by
            rw [mul_assoc, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
      _ = _ := by
        rw [← h i j, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  let e : Sections l r a ≃ Sections l r b :=
    { toFun := onSections l r a b u h
      invFun := onSections l r b a (fun i => (u i)⁻¹) g
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        change (↑((u i)⁻¹) : R i) * ((u i).val * x.val i) = x.val i
        rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := by
        intro x
        apply Subtype.ext
        funext i
        change (u i).val * ((↑((u i)⁻¹) : R i) * x.val i) = x.val i
        rw [← mul_assoc, Units.mul_inv, one_mul] }
  refine ⟨e, fun _ _ => rfl, ?_⟩
  intro f hf
  apply Equiv.ext
  intro x
  apply Subtype.ext
  exact funext (hf x)

end Q473.LogCanonical2435