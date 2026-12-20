import HilbertSingleDegree
namespace Q473Plus.Effect.Payload.HilbertSingle
variable {R L G : Type} [CommRing R] [Field L] {n d : ℕ}

noncomputable def equations (a : G → Exp n d → R) :
    Matrix (Fin n × G) (Exp n (d+1)) R :=
  Matrix.of fun p b => ∑ i, if step p.1 i = b then a p.2 i else 0

theorem specialize (f : R →+* L) (a : G → Exp n d → R) :
    (equations a).map f = multiplication (fun g i => f (a g i)) := by
  ext p b
  simp [equations, multiplication, gamma, map_sum, apply_ite f]

theorem specialize_minor (f : R →+* L) (a : G → Exp n d → R)
    {m : ℕ} (rows : Fin m → Fin n × G) (cols : Fin m → Exp n (d+1)) :
    f (((equations a).submatrix rows cols).det) =
      ((multiplication (fun g i => f (a g i))).submatrix rows cols).det := by
  rw [RingHom.map_det, ← specialize f a]
  rfl

theorem specialize_test (f : R →+* L) (a : G → Exp n d → R) (h : ℕ) :
    (∀ (rows : Fin (Fintype.card (Exp n (d+1)) - h + 1) ↪ Fin n × G)
       (cols : Fin (Fintype.card (Exp n (d+1)) - h + 1) ↪ Exp n (d+1)),
       f (((equations a).submatrix rows cols).det) = 0) ↔
    minors (multiplication (fun g i => f (a g i))) h := by
  simp only [specialize_minor, minors]

#print axioms specialize_test
end Q473Plus.Effect.Payload.HilbertSingle
