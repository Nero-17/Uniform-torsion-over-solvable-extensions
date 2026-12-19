import Q473Plus.Effect.DivisionPair
import Q473Plus.Effect.GroundDegree
noncomputable section
namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.Main Q473.ModelBridge Q473.DepthBridge
variable {K : Type} [Field K] {A : AbelianVariety K}
    {R : Type} [Ring R] [StarRing R] {L : Subring R}
    (P : BinaryProduct A A) (N : ℕ) (ident : ↥(groundOrder A) ≃+* ↥L)
    (hs : ∀ z ∈ L, star z ∈ L)
def groundLevel (z : L) : ↥(division A.Points N) →+ ↥(division A.Points N) where
  toFun x := ⟨(ident.symm z).val x.val,by
    change N • (ident.symm z).val x.val = 0
    rw [← map_nsmul,show N • x.val = 0 from x.property,map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add (ident.symm z).val x.val y.val)

theorem groundLevel_galois (z : L) (a : Field.absoluteGaloisGroup K)
    (x : ↥(division A.Points N)) :
    divisionGalois A N a (groundLevel N ident z x) =
      groundLevel N ident z (divisionGalois A N a x) := by
  apply Subtype.ext
  change a • (ident.symm z).val x.val = (ident.symm z).val (a • x.val)
  obtain ⟨f,hf⟩ := (ident.symm z).property
  rw [← hf]
  exact (f.equivariant a x.val).symm

def skewLevel (z : L) : ↥(division P.variety.Points N) →+ ↥(division P.variety.Points N) where
  toFun x := (divisionPair P.points N).symm
    (groundLevel N ident z ((divisionPair P.points N) x).2,
      -groundLevel N ident ⟨star z.val,hs _ z.property⟩ ((divisionPair P.points N) x).1)
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add,Prod.snd_add,Prod.fst_add,neg_add]
    rw [← map_add (divisionPair P.points N).symm]
    rfl

theorem skewLevel_apply (z : L) (x : ↥(division P.variety.Points N)) :
    divisionPair P.points N (skewLevel P N ident hs z x) =
    (groundLevel N ident z ((divisionPair P.points N) x).2,
      -groundLevel N ident ⟨star z.val,hs _ z.property⟩ ((divisionPair P.points N) x).1) :=
  AddEquiv.apply_symm_apply _ _

theorem skewLevel_galois (z : L) (a : Field.absoluteGaloisGroup K)
    (x : ↥(division P.variety.Points N)) :
    divisionGalois P.variety N a (skewLevel P N ident hs z x) =
      skewLevel P N ident hs z (divisionGalois P.variety N a x) := by
  have h (y : ↥(division P.variety.Points N)) :
      divisionPair P.points N (divisionGalois P.variety N a y) =
      ((divisionGalois A N a).prodCongr (divisionGalois A N a)) (divisionPair P.points N y) := by
    apply (divisionPair P.points N).symm.injective
    rw [AddEquiv.symm_apply_apply]
    apply Subtype.ext
    rw [divisionPair_galois,AddEquiv.symm_apply_apply]
    rfl
  apply (divisionPair P.points N).injective
  rw [h,skewLevel_apply,skewLevel_apply,h]
  apply Prod.ext
  · exact groundLevel_galois N ident z a _
  · exact (map_neg (divisionGalois A N a) _).trans
      (congrArg Neg.neg (groundLevel_galois N ident ⟨star z.val,hs _ z.property⟩ a _))
end Q473Plus.Effect.RankTables
end
