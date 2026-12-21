import MarkingDiagonalOrbitNative104
namespace Q473Plus.Lie.Grid.Model
variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  [Module (ZMod 3) V] [Module (ZMod 3) W]

theorem marking_point_orbit112 [Fintype (V ≃ₗ[ZMod 3] W)]
    (a : (V ≃ₗ[ZMod 3] W) → ↥(regularFree91 (V ≃ₗ[ZMod 3] V) Ω))
    (shift : ∀ r u, a (markingRight90 r u) = shiftFree91 (a r) u)
    {I : Type*} (z y : I → MarkingPair104 V W Ω) :
    (∀ i, finiteMoments94 a (z i).1 (z i).2 = finiteMoments94 a (y i).1 (y i).2) ↔
      ∃! u : I → (V ≃ₗ[ZMod 3] V), ∀ i, diagonal104 (z i) (u i) = y i := by
  constructor
  · intro h
    have ex (i : I) := (diagonal_fiber104 a shift (z i) (y i)).mp (h i)
    choose u hu using fun i => (ex i).exists
    refine ⟨u,hu,?_⟩
    intro t ht
    funext i
    exact (ex i).unique (ht i) (hu i)
  · rintro ⟨u,hu,_⟩ i
    apply (diagonal_fiber104 a shift (z i) (y i)).mpr
    exact ⟨u i,hu i,fun t ht => (diagonal_laws104 (z i) t (u i)).2.2
      (ht.trans (hu i).symm)⟩

#print axioms marking_point_orbit112
end Q473Plus.Lie.Grid.Model
