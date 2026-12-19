import Q473Plus.Effect.InvertibleProjector
import Q473Plus.Effect.Search
namespace Q473Plus.Effect.Payload
open Matrix LinearMap
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n k : ℕ}

theorem matrix_inner_inverse [Module.Projective R M] (B : Matrix (Fin n) (Fin k) R)
    (q : (Fin n → R) →ₗ[R] M) (surj : Function.Surjective q)
    (rel : LinearMap.range B.mulVecLin = LinearMap.ker q) :
    ∃ X : Matrix (Fin k) (Fin n) R, B * X * B = B := by
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  let t := LinearMap.id - s.comp q
  have ht (x) : t x ∈ LinearMap.range B.mulVecLin := by
    rw [rel,LinearMap.mem_ker]
    change q (x - s (q x)) = 0
    rw [map_sub,show q (s (q x)) = q x from LinearMap.congr_fun hs _,sub_self]
  obtain ⟨u,hu⟩ := Module.projective_lifting_property B.mulVecLin.rangeRestrict
    (t.codRestrict _ ht) (LinearMap.range_eq_top.mp B.mulVecLin.range_rangeRestrict)
  refine ⟨LinearMap.toMatrix' u,?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  simp only [Matrix.toLin'_apply,← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  have h : B.mulVec (u (B.mulVec x)) = t (B.mulVec x) :=
    congrArg Subtype.val (LinearMap.congr_fun hu (B.mulVec x))
  have hz : q (B.mulVec x) = 0 := LinearMap.mem_ker.mp (rel ▸
    (show B.mulVec x ∈ LinearMap.range B.mulVecLin from ⟨x,rfl⟩))
  rw [h]
  change B.mulVec x - s (q (B.mulVec x)) = _
  rw [hz,map_zero,sub_zero]

def scanInverse [DecidableEq R] (enum : ℕ → R) (onto : Function.Surjective enum)
    (B : Matrix (Fin n) (Fin k) R)
    (ok : ∃ X : Matrix (Fin k) (Fin n) R, B * X * B = B) :
    {X : Matrix (Fin k) (Fin n) R // B * X * B = B} := by
  let decode := fun a => (Encodable.decode (α := Fin k → Fin n → ℕ) a).getD 0
  let mat := fun a => Matrix.of fun i j => enum (decode a i j)
  have surj : Function.Surjective mat := by
    intro X
    choose u hu using fun i j => onto (X i j)
    exact ⟨Encodable.encode u,by ext i j; simp [mat,decode,hu]⟩
  let check := fun X : Matrix (Fin k) (Fin n) R => decide (B * X * B = B)
  have hit : ∃ X, check X = true := by simpa [check] using ok
  let ans := certificate mat surj check hit
  exact ⟨ans.val,of_decide_eq_true ans.property⟩
end Q473Plus.Effect.Payload
