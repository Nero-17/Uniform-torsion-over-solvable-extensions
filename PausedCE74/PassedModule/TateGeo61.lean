import TateGeo50

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473.ITateProd
open Q473.PrimeBridge

variable {K : Type} [Field K] {A B : AbelianVariety K}
  (P : BinaryProduct A B) (W : FinitePower P.variety 4) (n : ℕ)

noncomputable def geo61Division :
    ↥(division W.variety.Points n) ≃+
      (Fin 4 → ↥(division A.Points n) × ↥(division B.Points n)) where
  toFun x j := by
    have hx : n • x.val = 0 := x.property
    have h : n • geo40Product P W x.val = 0 := by rw [← map_nsmul, hx, map_zero]
    exact (⟨(geo40Product P W x.val j).1, congrArg (fun f : Fin 4 → A.Points × B.Points => (f j).1) h⟩,
      ⟨(geo40Product P W x.val j).2, congrArg (fun f : Fin 4 → A.Points × B.Points => (f j).2) h⟩)
  invFun z := by
    let f : Fin 4 → A.Points × B.Points := fun j => ((z j).1.val, (z j).2.val)
    have hf : n • f = 0 := by
      funext j
      exact Prod.ext (z j).1.property (z j).2.property
    refine ⟨(geo40Product P W).symm f, ?_⟩
    change n • (geo40Product P W).symm f = 0
    rw [← map_nsmul, hf, map_zero]
  left_inv x := Subtype.ext ((geo40Product P W).symm_apply_apply x.val)
  right_inv z := by
    funext j
    have hz := (geo40Product P W).apply_symm_apply
      (fun i => ((z i).1.val, (z i).2.val))
    exact Prod.ext (Subtype.ext (congrArg (fun f : Fin 4 → A.Points × B.Points => (f j).1) hz))
      (Subtype.ext (congrArg (fun f : Fin 4 → A.Points × B.Points => (f j).2) hz))
  map_add' x y := by
    funext j
    have h := map_add (geo40Product P W) x.val y.val
    exact Prod.ext (Subtype.ext (congrArg (fun f : Fin 4 → A.Points × B.Points => (f j).1) h))
      (Subtype.ext (congrArg (fun f : Fin 4 → A.Points × B.Points => (f j).2) h))

theorem geo61Inverse (z : Fin 4 → ↥(division A.Points n) × ↥(division B.Points n)) :
    ((geo61Division P W n).symm z).val =
      (geo40Product P W).symm (fun i => ((z i).1.val, (z i).2.val)) := rfl

theorem geo61Galois (σ : Field.absoluteGaloisGroup K)
    (x y : division W.variety.Points n) (hy : y.val = σ • x.val) (j : Fin 4) :
    ((geo61Division P W n y j).1.val, (geo61Division P W n y j).2.val) =
      (σ • (geo61Division P W n x j).1.val, σ • (geo61Division P W n x j).2.val) := by
  change geo40Product P W y.val j =
    (σ • (geo40Product P W x.val j).1, σ • (geo40Product P W x.val j).2)
  rw [hy]
  exact geo41Product P W σ x.val j

end Q473Plus.Effect.RankTables

