import TateNative100Frame
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables
variable {K : Type} [Field K] {n : ℕ} (A : AbelianVariety K)
  (b : (Fin n → ZMod 3) ≃+ ↥(division A.Points 3)) (J : Subgroup (Field.absoluteGaloisGroup K))

theorem frameOrder100 :
    ((geo7Rep A b).ker.comap J.subtype).index ≤ Nat.card (geo7Rep A b).range := by
  classical
  rw [frameIndex100]
  let ι : ((geo7Rep A b).comp J.subtype).range → (geo7Rep A b).range := fun x =>
    ⟨x.val, by obtain ⟨u, hu⟩ := x.property; exact ⟨u.val, hu⟩⟩
  apply Nat.card_le_card_of_injective ι
  intro x y he
  exact Subtype.ext (congrArg (fun z : (geo7Rep A b).range => z.val) he)

end Q473Plus.Effect.RankTables
