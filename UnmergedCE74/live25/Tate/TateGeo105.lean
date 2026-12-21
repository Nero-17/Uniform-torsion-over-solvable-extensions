import TateGeo91

namespace Q473Plus.Cad.LevelThree

variable {L : Type} [Field L]

theorem geo105Transfer (p n : ℕ) (x : Additive (rootsOfUnity (p^(n+1)) L)) :
    geo89Incl L (p^n) (rootDown91 p n x) =
      p • geo89Incl L (p^(n+1)) x := by
  rfl

theorem geo105Transfer_iff (p n : ℕ) (x : Additive (rootsOfUnity (p^(n+1)) L))
    (y : Additive (rootsOfUnity (p^n) L)) :
    rootDown91 p n x = y ↔ p • geo89Incl L (p^(n+1)) x = geo89Incl L (p^n) y := by
  rw [← geo105Transfer, (geo89Incl_injective (L := L) (p^n)).eq_iff]

theorem geo105Pairing (p n : ℕ)
    {U V U' V' : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup U'] [AddCommGroup V']
    (high : U →+ V →+ Additive Lˣ) (low : U' →+ V' →+ Additive Lˣ)
    (downA : U → U') (downB : V → V') (inclB : V' → V)
    (slot : ∀ x z, high x (inclB z) = low (downA x) z)
    (link : ∀ y, inclB (downB y) = p • y) (x : U) (y : V)
    (a : Additive (rootsOfUnity (p^(n+1)) L)) (b : Additive (rootsOfUnity (p^n) L))
    (ha : geo89Incl L (p^(n+1)) a = high x y)
    (hb : geo89Incl L (p^n) b = low (downA x) (downB y)) :
    rootDown91 p n a = b := by
  apply (geo105Transfer_iff p n a b).2
  rw [ha, hb]
  exact geo89Both p high low downA downB inclB slot link x y

end Q473Plus.Cad.LevelThree
