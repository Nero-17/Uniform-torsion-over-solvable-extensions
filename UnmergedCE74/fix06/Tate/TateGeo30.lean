import IRigidPrimary
import IImageGalois

namespace Q473Plus.Effect.RankTables
open Q473.ITateProd Q473.Variety Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge

variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

def geo30Primary (p : ℕ) (e : M ≃+ N) : ↥(primary p M) ≃+ ↥(primary p N) where
  toFun x := ⟨e x.val, by
    obtain ⟨n, hn⟩ := x.property
    refine ⟨n, ?_⟩
    rw [← map_nsmul, hn, map_zero]⟩
  invFun y := ⟨e.symm y.val, by
    obtain ⟨n, hn⟩ := y.property
    refine ⟨n, ?_⟩
    rw [← map_nsmul, hn, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

theorem geo30Primary_apply (p : ℕ) (e : M ≃+ N) (x : primary p M) :
    (geo30Primary p e x).val = e x.val := rfl

theorem geo30Primary_symm_apply (p : ℕ) (e : M ≃+ N) (y : primary p N) :
    ((geo30Primary p e).symm y).val = e.symm y.val := rfl

variable {K : Type} [Field K] (A B F : AbelianVariety K)
  (e : F.Points ≃+ (Fin 4 → A.Points × B.Points))
  (he : ∀ (σ : Field.absoluteGaloisGroup K) (x : F.Points) (j : Fin 4),
    e (σ • x) j = (σ • (e x j).1, σ • (e x j).2))

include he in
theorem geo30Four_apply (p : ℕ) (σ : Field.absoluteGaloisGroup K)
    (x y : primary p F.Points) (hy : y.val = σ • x.val) (j : Fin 4) :
    (geo30Primary p e y).val j =
      (σ • ((geo30Primary p e x).val j).1, σ • ((geo30Primary p e x).val j).2) := by
  rw [geo30Primary_apply, geo30Primary_apply, hy, he]

include he in
theorem geo30Four_symm (p : ℕ) (σ : Field.absoluteGaloisGroup K)
    (x y : primary p (Fin 4 → A.Points × B.Points))
    (hy : ∀ j, y.val j = (σ • (x.val j).1, σ • (x.val j).2)) :
    ((geo30Primary p e).symm y).val = σ • ((geo30Primary p e).symm x).val := by
  apply e.injective
  rw [geo30Primary_symm_apply, geo30Primary_symm_apply, e.apply_symm_apply]
  funext j
  rw [he, e.apply_symm_apply, hy]

end Q473Plus.Effect.RankTables
