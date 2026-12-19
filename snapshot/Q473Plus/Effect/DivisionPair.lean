import Q473Plus.Effect.LevelConjugation
noncomputable section
namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.Main Q473.ModelBridge Q473.DepthBridge
def divisionPair {P A B : Type} [AddCommGroup P] [AddCommGroup A] [AddCommGroup B]
    (e : P ≃+ (A × B)) (n : ℕ) :
    ↥(division P n) ≃+ (↥(division A n) × ↥(division B n)) where
  toFun x := by
    have h : n • e x.val = 0 := by
      rw [← map_nsmul, show n • x.val = 0 from x.property, map_zero]
    exact (⟨(e x.val).1, congrArg Prod.fst h⟩, ⟨(e x.val).2, congrArg Prod.snd h⟩)
  invFun x := ⟨e.symm (x.1.val,x.2.val), by
    change n • e.symm (x.1.val,x.2.val) = 0
    rw [← map_nsmul]
    have h : n • (x.1.val, x.2.val) = (0 : A × B) := Prod.ext x.1.property x.2.property
    rw [h, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (x.1.val,x.2.val)))
    · exact Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (x.1.val,x.2.val)))


  map_add' x y := by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (map_add e x.val y.val))
    · exact Subtype.ext (congrArg Prod.snd (map_add e x.val y.val))

variable {K : Type} [Field K] (A : AbelianVariety K) (N : ℕ)

def divisionGalois (a : Field.absoluteGaloisGroup K) :
    ↥(division A.Points N) ≃+ ↥(division A.Points N) where
  toFun x := ⟨a • x.val,by
    change N • (a • x.val) = 0
    rw [smul_comm,show N • x.val = 0 from x.property,smul_zero]⟩
  invFun x := ⟨a⁻¹ • x.val,by
    change N • (a⁻¹ • x.val) = 0
    rw [smul_comm,show N • x.val = 0 from x.property,smul_zero]⟩
  left_inv x := Subtype.ext (inv_smul_smul a x.val)
  right_inv x := Subtype.ext (smul_inv_smul a x.val)
  map_add' x y := Subtype.ext (smul_add a x.val y.val)

theorem divisionPair_galois (P : BinaryProduct A A) (a : Field.absoluteGaloisGroup K)
    (x : ↥(division A.Points N) × ↥(division A.Points N)) :
    ((divisionPair P.points N).symm
      (((divisionGalois A N a).prodCongr (divisionGalois A N a)) x)).val =
      a • ((divisionPair P.points N).symm x).val := by
  change P.points.symm (a • x.1.val,a • x.2.val) = a • P.points.symm (x.1.val,x.2.val)
  apply P.points.injective
  rw [P.points.apply_symm_apply]
  apply Prod.ext
  · rw [← P.fst_apply,GroundMap.equivariant,P.fst_apply,P.points.apply_symm_apply]
  · rw [← P.snd_apply,GroundMap.equivariant,P.snd_apply,P.points.apply_symm_apply]

theorem product_level_compat (P : BinaryProduct A A) {E : Type} [Ring E]
    (identify : E ≃+* ↥(geometricEndRing P.variety)) :
    let ρ := levelAction P.variety identify (divisionPair P.points N)
    let γ := realConjugation P.variety identify
    let σ := divisionGalois A N
    ∀ a f x, ρ (γ a f) x =
      ((σ a).prodCongr (σ a)) (ρ f (((σ a).prodCongr (σ a)).symm x)) :=
  level_compat P.variety identify _ _ (divisionPair_galois A N P)
end Q473Plus.Effect.RankTables
end
