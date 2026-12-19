import Q473Plus.Effect.DivisionPair
import Q473.Variety.Open
import Q473Plus.Effect.DivisionMatrix
import Q473Plus.Effect.DivisionFieldBase
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety Q473.ModelBridge Q473.PrimeBridge
variable {K : Type} [Field K] (A : AbelianVariety K) (N : ℕ)

noncomputable def divisionRep :
    (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Multiplicative (AddAut ↥(division A.Points N)) where
  toFun a := Multiplicative.ofAdd (divisionGalois A N a)
  map_one' := by
    apply AddEquiv.ext
    intro x
    exact Subtype.ext (one_smul (Field.absoluteGaloisGroup K) x.val)
  map_mul' a b := by
    apply AddEquiv.ext
    intro x
    exact Subtype.ext (mul_smul (show Field.absoluteGaloisGroup K from a)
      (show Field.absoluteGaloisGroup K from b) x.val)

theorem divisionRep_ker (a : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    a ∈ (divisionRep A N).ker ↔ ∀ x : ↥(division A.Points N),
      (show Field.absoluteGaloisGroup K from a) • x.val = x.val := by
  constructor
  · intro h x
    exact congrArg (fun f : Multiplicative (AddAut ↥(division A.Points N)) => (f.toAdd x).val)
      (show divisionRep A N a = 1 from h)
  · intro h
    exact AddEquiv.ext fun x => Subtype.ext (h x)

theorem divisionRep_open [Finite ↥(division A.Points N)] :
    IsOpen ((divisionRep A N).ker : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) := by
  have he : ((divisionRep A N).ker : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) =
      ⋂ x : ↥(division A.Points N), {a : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K |
        (show Field.absoluteGaloisGroup K from a) • x.val = x.val} := by
    ext a
    simp only [Set.mem_iInter,Set.mem_ofPred_eq,SetLike.mem_coe,divisionRep_ker]
  rw [he]
  exact isOpen_iInter_of_finite fun x => A.point_stabilizer_isOpen x.val

theorem division_field_exact [NumberField K] (hn : 0 < N) (analytic : GeometricUniformisation) :
    ∃ F : IntermediateField K (AlgebraicClosure K), FiniteDimensional K F ∧
      F.fixingSubgroup = (divisionRep A N).ker ∧
      Module.finrank K F = Nat.card (divisionRep A N).range ∧
      ∃ red : (divisionRep A N).range → Fin (2*A.dim) → Fin (2*A.dim) → ZMod N,
        Function.Injective red := by
  obtain ⟨ι,u,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 A
  let : NeZero N := ⟨hn.ne'⟩
  let : Finite ↥(division A.Points N) := (A.division_card_eq ι u N hn).1
  obtain ⟨f,hf⟩ := automorphism_matrix (A.divisionEquiv ι u N hn)
  let : Finite (Multiplicative (AddAut ↥(division A.Points N))) := Finite.of_injective (fun a : Multiplicative (AddAut ↥(division A.Points N)) => f a.toAdd) (fun _ _ h => congrArg Multiplicative.ofAdd (hf h))
  obtain ⟨F,hF,hd,he⟩ := action_fixed_field (divisionRep A N) (divisionRep_open A N)
  exact ⟨F,hF,he,hd,(fun a => f a.val.toAdd),
    fun _ _ h => Subtype.ext (congrArg Multiplicative.ofAdd (hf h))⟩

theorem division_field [NumberField K] (hn : 0 < N) (analytic : GeometricUniformisation) :
    ∃ F : IntermediateField K (AlgebraicClosure K), FiniteDimensional K F ∧
      (∀ a ∈ F.fixingSubgroup, ∀ x : ↥(division A.Points N),
        (show Field.absoluteGaloisGroup K from a) • x.val = x.val) ∧
      Module.finrank K F ≤ Nat.card (Fin (2*A.dim) → Fin (2*A.dim) → ZMod N) := by
  let : NeZero N := ⟨hn.ne'⟩
  obtain ⟨F,hF,he,hd,f,hf⟩ := division_field_exact A N hn analytic
  refine ⟨F,hF,?_,?_⟩
  · rw [he]
    exact fun a ha => (divisionRep_ker A N a).mp ha
  · rw [hd]
    exact Nat.card_le_card_of_injective f hf
end Q473Plus.Effect.RankTables
