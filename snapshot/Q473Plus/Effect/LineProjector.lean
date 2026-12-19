import Mathlib
namespace Q473Plus.Effect.Payload
open Matrix
variable {R : Type} [CommRing R] {n : ℕ}

structure LineProjector (P : Matrix (Fin n) (Fin n) R) : Prop where
  trace : ∑ i, P i i = 1
  minors : ∀ i j k l, P i j * P k l = P i l * P k j

namespace LineProjector
variable {P : Matrix (Fin n) (Fin n) R}

theorem cover (h : LineProjector P) : Ideal.span (Set.range fun i => P i i) = ⊤ := by
  rw [Ideal.eq_top_iff_one, ← h.trace]
  exact Ideal.sum_mem _ fun i _ => Ideal.subset_span (Set.mem_range_self i)

theorem idem (h : LineProjector P) : P * P = P := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [fun k => h.minors i k k j]
  rw [← Finset.mul_sum,h.trace,mul_one]

theorem column (h : LineProjector P) (i : Fin n) :
    P.mulVec (fun j => P j i) = fun j => P j i := by
  funext j
  exact congrArg (fun M => M j i) h.idem

theorem expand (h : LineProjector P) (i : Fin n) (v : Fin n → R)
    (fix : P.mulVec v = v) (k : Fin n) : P i i * v k = P k i * v i := by
  calc
    _ = P i i * P.mulVec v k := by rw [fix]
    _ = P k i * P.mulVec v i := by
      simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc,← mul_assoc,h.minors i i k j,mul_comm (P i j)]
    _ = _ := by rw [fix]

theorem transport (h : LineProjector P) {S : Type} [CommRing S] (f : R →+* S) :
    LineProjector (P.map f) := by
  constructor
  · simpa [map_sum] using congrArg f h.trace
  · intro i j k l
    simpa using congrArg f (h.minors i j k l)

def frame (h : LineProjector P) (i : Fin n) (u : R) (hu : u * P i i = 1) :
    R ≃ₗ[R] LinearMap.range P.mulVecLin where
  toFun a := ⟨fun j => a * P j i, a • (fun j => P j i), by
    rw [map_smul]
    exact congrArg (a • ·) (h.column i)⟩
  invFun v := u * v.val i
  left_inv a := by change u * (a * P i i) = a; rw [mul_left_comm,hu,mul_one]
  right_inv v := by
    have fix : P.mulVec v.val = v.val := by
      obtain ⟨w,hw⟩ := v.property
      change P.mulVec w = v.val at hw
      rw [← hw,Matrix.mulVec_mulVec,h.idem]
    apply Subtype.ext
    funext k
    change u * v.val i * P k i = v.val k
    rw [mul_assoc,mul_comm (v.val i),← h.expand i v.val fix k,← mul_assoc,hu,one_mul]
  map_add' a b := by ext k; exact add_mul a b _
  map_smul' a b := by ext k; exact mul_assoc a b _
end LineProjector
end Q473Plus.Effect.Payload
