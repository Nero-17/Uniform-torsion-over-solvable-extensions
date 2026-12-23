import Mathlib

namespace Q473.Pack2223

abbrev Index (r m : ℕ) :=
  (Fin r × Fin r × Fin r) ⊕ (Fin r × Fin m × Fin m) ⊕ Fin m

abbrev Data (r m : ℕ) (R : Type*) :=
  (Fin r → Fin r → Fin r → R) × (Fin r → Matrix (Fin m) (Fin m) R) × (Fin m → R)

variable {r m : ℕ} {R : Type*}

def encode (x : Data r m R) : Index r m → R
  | .inl (i,j,k) => x.1 i j k
  | .inr (.inl (i,j,k)) => x.2.1 i j k
  | .inr (.inr i) => x.2.2 i

def decode (x : Index r m → R) : Data r m R :=
  (fun i j k => x (.inl (i,j,k)),
   fun i => Matrix.of fun j k => x (.inr (.inl (i,j,k))),
   fun i => x (.inr (.inr i)))

theorem decode_encode (x : Data r m R) : decode (encode x) = x := by
  rfl

theorem encode_decode (x : Index r m → R) : encode (decode x) = x := by
  funext a
  rcases a with ⟨i,j,k⟩ | (⟨i,j,k⟩ | i) <;> rfl

def pack : Data r m R ≃ (Index r m → R) where
  toFun := encode
  invFun := decode
  left_inv := decode_encode
  right_inv := encode_decode

variable [CommRing R]

theorem transfer (p : R) (t : ℕ) (x : Index r m → R) (y : Data r m R) :
    (∀ a, p ^ t ∣ x a - encode y a) ↔
    (∀ i j k, p ^ t ∣ (decode x).1 i j k - y.1 i j k) ∧
    (∀ i j k, p ^ t ∣ y.2.1 i j k - (decode x).2.1 i j k) ∧
    (∀ i, p ^ t ∣ (decode x).2.2 i - y.2.2 i) := by
  constructor
  · intro h
    refine ⟨fun i j k => h (.inl (i,j,k)), ?_, fun i => h (.inr (.inr i))⟩
    intro i j k
    rw [← neg_sub, dvd_neg]
    exact h (.inr (.inl (i,j,k)))
  · rintro ⟨hc, hm, hv⟩ a
    rcases a with ⟨i,j,k⟩ | (⟨i,j,k⟩ | i)
    · exact hc i j k
    · rw [← neg_sub, dvd_neg]
      exact hm i j k
    · exact hv i

#print axioms decode_encode
#print axioms encode_decode
#print axioms pack
#print axioms transfer

end Q473.Pack2223
