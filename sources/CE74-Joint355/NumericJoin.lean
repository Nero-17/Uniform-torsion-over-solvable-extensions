import ExactJoin
import NumericLeaf
import Q473Plus.Effect.MachineCount

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily

theorem numericSearchCode (trial : ℕ → ℕ → Option ℕ) (ht : Computable₂ trial) :
    ∃ code : Nat.Partrec.Code, ∀ (key : ℕ) (P : ℕ → Prop),
      (∀ i y, trial key i = some y → P y) →
      (∃ i y, trial key i = some y) →
      ∃ y ∈ code.eval key, P y := by
  obtain ⟨code,hcode⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (Partrec.rfindOpt ht))
  refine ⟨code,?_⟩
  intro key P sound complete
  rw [hcode]
  have hd : (Nat.rfindOpt (trial key)).Dom := Nat.rfindOpt_dom.mpr complete
  obtain ⟨i,hi⟩ := Nat.rfindOpt_spec (Part.get_mem hd)
  exact ⟨_,Part.get_mem hd,sound i _ hi⟩

variable {K : Type} [Field K] [NumberField K] [DecidableEq K]
  {T B : Scheme.{0}} [IsIntegral T]

theorem numericExactCount (trial : ℕ → ℕ → Option ℕ) (ht : Computable₂ trial) :
    ∃ code : Nat.Partrec.Code, ∀ (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t]
      (ref : primeSolverReference) (s : B ⟶ Spec (CommRingCat.of K)),
      ∀ key : ℕ, topologicalKrullDim T = 1 →
      ExactAnswer t ref (fun Z => IsClosed Z ∧ genericPoint T ∉ Z ∧
        (∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ →
          y (IsLocalRing.closedPoint K) ∈ Z) ∧
        (∀ i y, trial key i = some y → NumericLeaf Z y) ∧
        (∀ y, NumericLeaf Z y → ∃ i m, trial key i = some m)) →
      ExactAnswer t ref (fun Z => ∃ y : ℕ, y ∈ code.eval key ∧
        NumericLeaf Z y ∧ Degree.familyBound (wholeCurveProduct t s) y) := by
  obtain ⟨code,run⟩ := numericSearchCode trial ht
  refine ⟨code,?_⟩
  intro t _ ref s key dim answer
  obtain ⟨R,ring,dom,algebra,j,imm,r,base,cl,miss,cover,sound,test⟩ := answer
  refine ⟨R,ring,dom,algebra,j,imm,r,base,?_⟩
  have fin := curve_closed_finite t dim _ cl ⟨_,miss⟩
  obtain ⟨upper,leaf⟩ := numericLeaf_exists fin
  have complete := test upper leaf
  obtain ⟨y,hy,cert⟩ := run key _ sound complete
  exact ⟨y,hy,cert,whole_curve_product_bound t s dim _ cl ⟨_,miss⟩ cover cert.bound⟩

end Q473Plus.Effect.Payload
