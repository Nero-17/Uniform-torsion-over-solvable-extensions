import Q473.PolarBridge.KernelLevel
import Q473.Variety.Descent

noncomputable section
namespace Q473.PolarBridge.TorsionEmbedding

open Q473.Variety Q473.Fields Q473.Main
variable {K : Type} [Field K] {X : AbelianVariety K}
    {T : Type} [AddCommGroup T] {u : ℕ} [Module (ZMod (3 ^ u)) T]
    (D : TorsionEmbedding X u T) (F : IntermediateField K (AlgebraicClosure K))

abbrev fieldOverBase : IntermediateField K (AlgebraicClosure K) :=
  (D.levelField F).restrictScalars K

/-- All points killed by the level descend to the field of the action
kernel. This uses the geometric point's own affine chart. -/
theorem rational (x : T) : D.emb x ∈ (X.toGeometric (D.fieldOverBase F)).range := by
  obtain ⟨c⟩ := X.has_chart (D.emb x)
  apply X.mem_range_toGeometric_of_chart _ _ c
  intro r
  change c.f r ∈ D.levelField F
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro σ hs
  have ht : D.relativeAction F σ = 1 := MonoidHom.mem_ker.mp hs
  exact ((c.smul_eq_iff (restrictGal K ↥F (AlgebraicClosure K) σ)).mp
    ((D.relativeAction_emb F σ x).symm.trans (by rw [ht]; rfl))) r

def rationalPoint (x : T) : X.fieldPoints (D.fieldOverBase F) :=
  (D.rational F x).choose

theorem rationalPoint_spec (x : T) :
    X.toGeometric (D.fieldOverBase F) (D.rationalPoint F x) = D.emb x :=
  (D.rational F x).choose_spec

def marking : T ≃+ ↥(division (X.fieldPoints (D.fieldOverBase F)) (3 ^ u)) := by
  let f : T →+ ↥(division (X.fieldPoints (D.fieldOverBase F)) (3 ^ u)) :=
    AddMonoidHom.mk' (fun x => ⟨D.rationalPoint F x, by
      change (3 : ℕ) ^ u • D.rationalPoint F x = 0
      apply X.toGeometric_injective (D.fieldOverBase F)
      rw [map_nsmul, D.rationalPoint_spec, D.killed, map_zero]⟩) (by
      intro x y
      apply Subtype.ext
      change D.rationalPoint F (x + y) = D.rationalPoint F x + D.rationalPoint F y
      apply X.toGeometric_injective (D.fieldOverBase F)
      rw [D.rationalPoint_spec, map_add, map_add, D.rationalPoint_spec, D.rationalPoint_spec])
  apply AddEquiv.ofBijective f
  constructor
  · intro x y h
    apply D.injective
    rw [← D.rationalPoint_spec F x, ← D.rationalPoint_spec F y]
    exact congrArg (X.toGeometric (D.fieldOverBase F)) (congrArg Subtype.val h)
  · intro y
    obtain ⟨x, hx⟩ := D.surj (X.toGeometric (D.fieldOverBase F) y.val) (by
      rw [← map_nsmul, show (3 : ℕ) ^ u • y.val = 0 from y.property, map_zero])
    exact ⟨x, Subtype.ext (X.toGeometric_injective _ ((D.rationalPoint_spec F x).trans hx))⟩

theorem marking_spec (x : T) :
    X.toGeometric (D.fieldOverBase F) (D.marking F x).val = D.emb x :=
  D.rationalPoint_spec F x

end Q473.PolarBridge.TorsionEmbedding
end
