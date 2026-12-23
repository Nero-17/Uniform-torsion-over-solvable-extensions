import Mathlib

namespace Q473.CE74.Word2215
open MvPolynomial
noncomputable section

abbrev Vars (r m : ℕ) :=
  (Fin r × Fin r × Fin r) ⊕ ((Fin r × Fin m × Fin m) ⊕ Fin m)

def Word (r : ℕ) : ℕ → Type
  | 0 => Fin r
  | n + 1 => Word r n × Word r n

variable {r m : ℕ} {R : Type*} [CommRing R]

def coord (a : Vars r m → R) : (n : ℕ) → Word r n → Fin r → R
  | 0, w, k => if (show Fin r from w) = k then 1 else 0
  | n + 1, w, k =>
    let p : Word r n × Word r n := w
    ∑ i : Fin r, ∑ j : Fin r,
      coord a n p.1 i * coord a n p.2 j * a (.inl (i,j,k))

def action (a : Vars r m → R) (n : ℕ) (w : Word r n) (s : Fin m) : R :=
  ∑ i : Fin r, coord a n w i *
    ∑ t : Fin m, a (.inr (.inl (i,s,t))) * a (.inr (.inr t))

abbrev Poly (r m : ℕ) := MvPolynomial (Vars r m) ℤ

def wordPoly (n : ℕ) (w : Word r n) (k : Fin r) : Poly r m :=
  coord (X : Vars r m → Poly r m) n w k

def actionPoly (n : ℕ) (w : Word r n) (s : Fin m) : Poly r m :=
  action (X : Vars r m → Poly r m) n w s

theorem specialize_coord (a : Vars r m → R) (n : ℕ) (w : Word r n) (k : Fin r) :
    eval₂Hom (Int.castRingHom R) a (wordPoly n w k) = coord a n w k := by
  unfold wordPoly
  induction n generalizing k with
  | zero =>
    simp only [coord]
    split <;> simp
  | succ n ih =>
    simp only [coord, map_sum, map_mul, eval₂Hom_X', ih]

theorem specialize_action (a : Vars r m → R) (n : ℕ) (w : Word r n) (s : Fin m) :
    eval₂Hom (Int.castRingHom R) a (actionPoly n w s) = action a n w s := by
  have h := specialize_coord a n w
  unfold wordPoly at h
  simp only [actionPoly, action, map_sum, map_mul, eval₂Hom_X', h]

#print axioms specialize_coord
#print axioms specialize_action
end
end Q473.CE74.Word2215
