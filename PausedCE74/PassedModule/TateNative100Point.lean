import TateNative95Iso
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
variable {K : Type} [Field K] {n : ℕ} (A : AbelianVariety K)
  (b : (Fin n → ZMod 3) ≃+ ↥(division A.Points 3)) (J : Subgroup (Field.absoluteGaloisGroup K))

theorem pointComap100 (v : Fin n → ZMod 3) (s : J) :
    s ∈ (MulAction.stabilizer (Equiv.Perm (Fin n → ZMod 3)) v).comap
      ((geo7Rep A b).comp J.subtype) ↔ s.val • (b v).val = (b v).val := by
  change geo7Perm A b s.val v = v ↔ _
  rw [← geo7_apply A b s.val v]
  exact ⟨fun h => congrArg (fun z => (b z).val) h, fun h => b.injective (Subtype.ext h)⟩

end Q473Plus.Effect.RankTables
