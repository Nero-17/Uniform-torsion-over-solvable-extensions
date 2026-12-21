import TateNative95Iso
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
variable {K : Type} [Field K] {n : ℕ} (A : AbelianVariety K)
  (b : (Fin n → ZMod 3) ≃+ ↥(division A.Points 3)) (J : Subgroup (Field.absoluteGaloisGroup K))

theorem pointKernel100 :
    (⨅ v : Fin n → ZMod 3, (MulAction.stabilizer (Equiv.Perm (Fin n → ZMod 3)) v).comap
      ((geo7Rep A b).comp J.subtype)) = (geo7Rep A b).ker.comap J.subtype := by
  apply SetLike.ext
  intro s
  rw [Subgroup.mem_iInf]
  change (∀ v, geo7Rep A b s.val v = v) ↔ geo7Rep A b s.val = 1
  exact ⟨fun h => Equiv.ext h, fun h v => by rw [h]; rfl⟩

end Q473Plus.Effect.RankTables
