import Q473Plus.Effect.PresentationAtlas
import Q473Plus.Effect.SmoothRefinement
namespace Q473Plus.Effect.Payload
open Matrix Module
variable {K R M : Type} [Field K] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module R M] {n k : ℕ}

theorem split_matrix_certificate (B : Matrix (Fin n) (Fin k) R)
    (X : Matrix (Fin k) (Fin n) R) (ok : B * X * B = B)
    (q : (Fin n → R) →ₗ[R] M) (surj : Function.Surjective q)
    (rel : LinearMap.range B.mulVecLin = LinearMap.ker q) [Module.Projective R M] :
    ∃ t : M →ₗ[R] (Fin n → R), (∀ y, q (t y) = y) ∧
      (∀ y, t (q y) = (1 - B * X).mulVec y) ∧
      (∀ i j, t (q (Pi.single j 1)) i = (1 - B * X : Matrix (Fin n) (Fin n) R) i j) := by
  let P := 1 - B * X
  have zero : LinearMap.ker q ≤ LinearMap.ker P.mulVecLin := by
    rw [← rel]
    rintro _ ⟨x,rfl⟩
    change P.mulVec (B.mulVec x) = 0
    rw [Matrix.mulVec_mulVec,show P * B = 0 by
      rw [show P = 1 - B * X from rfl, Matrix.sub_mul,Matrix.one_mul,ok,sub_self],Matrix.zero_mulVec]
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  let t := P.mulVecLin.comp s
  have val (x) : t (q x) = P.mulVec x := by
    have h : s (q x) - x ∈ LinearMap.ker q := by
      rw [LinearMap.mem_ker,map_sub,show q (s (q x)) = q x from LinearMap.congr_fun hs _,sub_self]
    have z := LinearMap.mem_ker.mp (zero h)
    rw [map_sub,sub_eq_zero] at z
    exact z
  refine ⟨t,?_,val,?_⟩
  · intro x
    obtain ⟨x,rfl⟩ := surj x
    have h : q (B.mulVec (X.mulVec x)) = 0 := LinearMap.mem_ker.mp
      (rel ▸ (show B.mulVec (X.mulVec x) ∈ LinearMap.range B.mulVecLin from ⟨_,rfl⟩))
    rw [val,show P = 1 - B * X from rfl,Matrix.sub_mulVec,Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec,map_sub,h,sub_zero]
  · intro i j
    rw [val]
    change P.mulVec _ i = P i j
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]

def scan_projector [DecidableEq R] [Encodable K] [Module.Projective R M]
    (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (B : Matrix (Fin n) (Fin k) R) (v : Fin n → M)
    (presented : ∃ q : (Fin n → R) →ₗ[R] M, Function.Surjective q ∧
      LinearMap.range B.mulVecLin = LinearMap.ker q ∧ ∀ i, q (Pi.single i 1) = v i) :
    {P : Matrix (Fin n) (Fin n) R // P * P = P ∧
      ∃ t : M →ₗ[R] (Fin n → R), (∀ y, ∑ i, t y i • v i = y) ∧
        ∀ i j, t (v j) i = P i j} := by
  have hit : ∃ X : Matrix (Fin k) (Fin n) R, B * X * B = B := by
    obtain ⟨q,s,h,_⟩ := presented
    exact matrix_inner_inverse B q s h
  let X := scanInverse (chartEnum (K := K) x) (chartEnum_onto x full) B hit
  refine ⟨1 - B * X.val,?_,?_⟩
  · have idemp : B * X.val * (B * X.val) = B * X.val := by
      rw [← Matrix.mul_assoc,X.property]
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,idemp,sub_self,sub_zero]
  obtain ⟨q,s,h,hv⟩ := presented
  obtain ⟨t,sec,_,coeff⟩ := split_matrix_certificate B X.val X.property q s h
  refine ⟨t,?_,fun i j => by rw [← hv]; exact coeff i j⟩
  intro y
  simp_rw [← hv,← map_smul,← map_sum]
  have eq : ∑ i, t y i • Pi.single i (1 : R) = t y := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [eq,sec]
end Q473Plus.Effect.Payload
