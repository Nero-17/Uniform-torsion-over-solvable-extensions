import Mathlib

namespace Q473.CE74.Action778

open Matrix

abbrev I₄ := Fin 2 ⊕ Fin 2

variable {R k : Type*} [CommRing R] [Field k]

def reduction (r : R →+* k) :
    symplecticGroup (Fin 2) R →* symplecticGroup (Fin 2) k where
  toFun A := ⟨A.val.map r, SymplecticGroup.map_mem A.property r⟩
  map_one' := by
    apply Subtype.ext
    change (1 : Matrix I₄ I₄ R).map r = 1
    exact Matrix.map_one _ (map_zero r) (map_one r)
  map_mul' A B := by
    apply Subtype.ext
    change (A.val * B.val).map r = A.val.map r * B.val.map r
    exact Matrix.map_mul

theorem compatible (r : R →+* k) (A : symplecticGroup (Fin 2) R) (v : I₄ → R) :
    r ∘ (A.val *ᵥ v) = (reduction r A).val *ᵥ (r ∘ v) := by
  funext i
  exact RingHom.map_mulVec r A.val v i

theorem faithful (A B : symplecticGroup (Fin 2) k)
    (h : ∀ v : I₄ → k, A.val *ᵥ v = B.val *ᵥ v) : A = B := by
  apply Subtype.ext
  ext i j
  have hc := h (Pi.single j 1)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hc
  exact congrFun hc i

end Q473.CE74.Action778
