import Q473Plus.Effect.FamilySeed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas TopologicalSpace
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
section
attribute [local instance] specializationOrder
theorem dimensionOfFibres {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T0Space X] [T0Space Y] [QuasiSober X] [QuasiSober Y]
    (f : X → Y) (hf : Continuous f) (m : ℕ)
    (h : ∀ b, topologicalKrullDim ↥(f ⁻¹' {b}) ≤ m) :
    topologicalKrullDim X ≤ (m + 1) * topologicalKrullDim Y + m := by
  unfold topologicalKrullDim
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
      Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  refine Order.krullDim_le_of_krullDim_preimage_le' f (fun x y hxy =>
    Specializes.map (show y ⤳ x from hxy) hf) ?_
  intro b
  let e : ↥(f ⁻¹' {b}) → IrreducibleCloseds ↥(f ⁻¹' {b}) :=
    fun x => ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  have iff (x y : ↥(f ⁻¹' {b})) : e x ≤ e y ↔ x ≤ y := by
    change closure {x} ⊆ closure {y} ↔ (y : X) ⤳ (x : X)
    rw [← specializes_iff_closure_subset,subtype_specializes_iff]
  have sm : StrictMono e := fun x y xy => lt_of_le_not_ge ((iff x y).mpr xy.le)
    (fun h => xy.not_ge ((iff y x).mp h))
  exact (Order.krullDim_le_of_strictMono e sm).trans (h b)
end

theorem towerBound {K : Type} [Field K] (a : Ranked K) (n : ℕ)
    (dim : topologicalKrullDim a.family.B ≤ a.d.pred)
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.family.powers.p i ⁻¹' {b}) ≤ a.r.pred) :
    ∃ D : ℕ → ℕ, ∀ i < n, topologicalKrullDim (a.family.powers.W i) < D i := by
  let D : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) a.d.pred (fun _ k => (a.r.pred + 1) * k + a.r.pred)
  have bd (i : ℕ) (hi : i ≤ n) : topologicalKrullDim (a.family.powers.W i) ≤ (Nat.cast (D i) : WithBot ENat) := by
    induction i with
    | zero => exact dim
    | succ i ih =>
      have step := dimensionOfFibres (a.family.powers.p i) (a.family.powers.p i).continuous
        a.r.pred (fib i hi)
      refine step.trans ?_
      change _ ≤ (↑((a.r.pred + 1) * D i + a.r.pred) : WithBot ENat)
      push_cast
      gcongr
      exact ih (Nat.le_of_succ_le hi)
  refine ⟨fun i => D i + 1,fun i hi => lt_of_le_of_lt (bd i hi.le) ?_⟩
  exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
#print axioms towerBound
set_option maxHeartbeats 2000000
theorem finiteDimensionSeedAtlas {K : Type} [Field K] (a : Ranked K) (n : ℕ)
    [IsIntegral a.family.B] [GeometricallyIntegral a.family.π]
    [LocallyOfFiniteType a.family.t]
    [Smooth a.family.π]
    (hr : 0 < a.r) (hd : 0 < a.d)
    (dim : topologicalKrullDim a.family.B ≤ a.d.pred)
    (fib : ∀ i < n, ∀ b, topologicalKrullDim ↥(a.family.powers.p i ⁻¹' {b}) ≤ a.r.pred) :
    ∃ C : SeedAtlas a n, C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)) := by
  obtain ⟨D,bound⟩ := towerBound a n dim fib
  exact familySeedAtlas a n hr hd dim D bound fib
#print axioms finiteDimensionSeedAtlas
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
