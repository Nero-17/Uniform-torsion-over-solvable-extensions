import HilbertSingleCover
namespace Q473Plus.Effect.Payload.HilbertSingle
variable {L : Type} [Field L] {n d : ℕ}

theorem chart_cover_rank (S : Submodule L (Exp n d → L)) :
    ∃ s : Finset (Exp n d), s.card = Module.finrank L S ∧
      ∃ z : Free (indexMap s) → L,
      LinearIndependent L (chartRow (indexMap s) (pad (indexMap s) z)) ∧
      Submodule.span L (Set.range (chartRow (indexMap s) (pad (indexMap s) z))) = S := by
  obtain ⟨s,e,h⟩ := projection_exists S
  refine ⟨s, ?_, chart_of_projection (indexMap s) S e h⟩
  simpa using e.finrank_eq.symm

def chartEquations (s : Finset (Exp n d)) (z : Free (indexMap s) → L) (h : ℕ) : Prop :=
    ∀ (rows : Fin (Fintype.card (Exp n (d+1)) - h + 1) ↪ Fin n × ↥s)
       (cols : Fin (Fintype.card (Exp n (d+1)) - h + 1) ↪ Exp n (d+1)),
       MvPolynomial.eval₂Hom (Int.castRingHom L) z
         (((equations (universalRows (indexMap s))).submatrix rows cols).det) = 0

theorem chart_criterion (S : Submodule L (Exp n d → L)) (h : ℕ) (P : Prop)
    (criterion : ∀ (s : Finset (Exp n d)) (a : ↥s → Exp n d → L),
      LinearIndependent L a → Submodule.span L (Set.range a) = S →
        (P ↔ minors (multiplication a) h)) :
    P ↔ ∃ s : Finset (Exp n d), s.card = Module.finrank L S ∧
      ∃ z : Free (indexMap s) → L,
      Submodule.span L (Set.range (chartRow (indexMap s) (pad (indexMap s) z))) = S ∧
      chartEquations s z h := by
  constructor
  · intro hp
    obtain ⟨s,hs,z,hi,he⟩ := chart_cover_rank S
    exact ⟨s,hs,z,he,(universal_test (indexMap s) z h).mpr ((criterion s _ hi he).mp hp)⟩
  · rintro ⟨s,_,z,he,hz⟩
    exact (criterion s _ (chartRow_independent (indexMap s) _) he).mpr
      ((universal_test (indexMap s) z h).mp hz)

#print axioms chart_criterion
end Q473Plus.Effect.Payload.HilbertSingle
