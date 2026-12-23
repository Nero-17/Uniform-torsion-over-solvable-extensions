import Mathlib
namespace Q473.Cochain2048
theorem exact_splitting_2048 {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C]
    (D : A →ₗ[K] B) (E : B →ₗ[K] C) (h : E.ker = D.range) :
    ∃ (P : B →ₗ[K] A) (Q : C →ₗ[K] B), D.comp P + Q.comp E = LinearMap.id := by
  obtain ⟨s, hs⟩ := E.rangeRestrict.exists_rightInverse_of_surjective E.range_rangeRestrict
  obtain ⟨Q, hQ⟩ := s.exists_extend
  have he (x : B) : E (Q (E x)) = E x := by
    have e : Q (E x) = s (E.rangeRestrict x) :=
      DFunLike.congr_fun hQ (E.rangeRestrict x)
    rw [e]
    exact congrArg Subtype.val (DFunLike.congr_fun hs (E.rangeRestrict x))
  let R : B →ₗ[K] B := LinearMap.id - Q.comp E
  have hr (x : B) : R x ∈ D.range := by
    rw [← h, LinearMap.mem_ker]
    change E (x - Q (E x)) = 0
    rw [map_sub, he, sub_self]
  obtain ⟨t, ht⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  let T := R.codRestrict D.range hr
  refine ⟨t.comp T, Q, ?_⟩
  apply LinearMap.ext
  intro x
  have hd : D (t (T x)) = R x :=
    congrArg Subtype.val (DFunLike.congr_fun ht (T x))
  change D (t (T x)) + Q (E x) = x
  rw [hd]
  exact sub_add_cancel x (Q (E x))

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

-- Two-cochain coordinates are (e,f), (f,H), (H,e).
def curvature (x y z : L) : L × L × L :=
  (⁅x,y⁆ - z, ⁅y,z⁆ - (y+y), ⁅z,x⁆ - (x+x))

def cyclic (x y z : L) (r : L × L × L) : L :=
  ⁅z,r.1⁆ + ⁅x,r.2.1⁆ + ⁅y,r.2.2⁆

private theorem reverseBracket (a b : L) : ⁅b,a⁆ = -⁅a,b⁆ := by
  apply eq_neg_iff_add_eq_zero.mpr
  have h := lie_self (b+a)
  rw [add_lie, lie_add, lie_add] at h
  simpa only [lie_self, zero_add, add_zero] using h

theorem bianchi (x y z : L) : cyclic x y z (curvature x y z) = 0 := by
  simp only [cyclic, curvature, lie_sub, lie_add, lie_self]
  have h₁ : ⁅y,x⁆ = -⁅x,y⁆ := reverseBracket x y
  have h₂ : ⁅z,x⁆ = -⁅x,z⁆ := reverseBracket x z
  have h₃ : ⁅z,⁅x,y⁆⁆ = -⁅⁅x,y⁆,z⁆ := reverseBracket ⁅x,y⁆ z
  rw [h₁, h₂, lie_neg, h₃, leibniz_lie x y z]
  abel

abbrev Triple (M : Type*) := M × M × M

-- The differential in direction (a,b,c) is the linear part of curvature.
def differential (x y z : L) (t : Triple L) : Triple L :=
  (⁅t.1,y⁆ + ⁅x,t.2.1⁆ - t.2.2,
   ⁅t.2.1,z⁆ + ⁅y,t.2.2⁆ - (t.2.1+t.2.1),
   ⁅t.2.2,x⁆ + ⁅z,t.1⁆ - (t.1+t.1))

-- Whitehead II is invoked only at an exact triple. The same maps D,E
-- occur in the coordinate formulas, exactness and the resulting splitting.
theorem bianchi_and_split (x y z : L)
    (D : Triple L →ₗ[K] Triple L) (E : Triple L →ₗ[K] L)
    (hD : ∀ t, D t = differential x y z t)
    (hE : ∀ r, E r = cyclic x y z r)
    (whitehead : ⁅x,y⁆ = z → ⁅y,z⁆ = y+y → ⁅z,x⁆ = x+x →
      E.ker = D.range) :
    E (curvature x y z) = 0 ∧
    (curvature x y z = 0 →
      ∃ (P : Triple L →ₗ[K] Triple L) (Q : L →ₗ[K] Triple L),
        D.comp P + Q.comp E = LinearMap.id ∧
        ∀ r, differential x y z (P r) + Q (cyclic x y z r) = r) := by
  refine ⟨(hE _).trans (bianchi x y z), ?_⟩
  intro h
  have hxy : ⁅x,y⁆ - z = 0 := congrArg Prod.fst h
  have hyz : ⁅y,z⁆ - (y+y) = 0 := congrArg (fun t : Triple L => t.2.1) h
  have hzx : ⁅z,x⁆ - (x+x) = 0 := congrArg (fun t : Triple L => t.2.2) h
  obtain ⟨P, Q, eq⟩ := exact_splitting_2048 D E
    (whitehead (sub_eq_zero.mp hxy) (sub_eq_zero.mp hyz) (sub_eq_zero.mp hzx))
  refine ⟨P, Q, eq, fun r => ?_⟩
  rw [← hD, ← hE]
  exact LinearMap.congr_fun eq r

end Q473.Cochain2048
