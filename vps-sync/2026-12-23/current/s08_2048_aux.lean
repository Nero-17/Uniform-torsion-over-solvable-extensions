import Mathlib

namespace Q473.Whitehead2048

variable {K : Type*} [Field K]

/-- The coefficient module is the target Lie algebra with action ad ∘ u.
The representation identity needs the exact homomorphism hypothesis. -/
theorem adjoint_action {S L : Type*} [LieRing S] [LieAlgebra K S]
    [LieRing L] [LieAlgebra K L] (u : S →ₗ⁅K⁆ L) (x y : S) (z : L) :
    ⁅u x, ⁅u y, z⁆⁆ = ⁅u ⁅x, y⁆, z⁆ + ⁅u y, ⁅u x, z⁆⁆ := by
  rw [u.map_lie]
  exact leibniz_lie (u x) (u y) z

variable {A B C : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

/-- Apply to degrees 1,2,3 of the same adjoint coefficient complex.
The input equality is precisely the external second Whitehead lemma. -/
theorem split_two (D : A →ₗ[K] B) (E : B →ₗ[K] C)
    (whitehead : LinearMap.ker E = LinearMap.range D) :
    ∃ (P : B →ₗ[K] A) (Q : C →ₗ[K] B),
      D.comp P + Q.comp E = LinearMap.id := by
  obtain ⟨s, hs⟩ := E.rangeRestrict.exists_rightInverse_of_surjective E.range_rangeRestrict
  obtain ⟨Q, hQ⟩ := s.exists_extend
  have hEQ (b : B) : E (Q (E b)) = E b := by
    have h : Q (E b) = s (E.rangeRestrict b) :=
      LinearMap.congr_fun hQ (E.rangeRestrict b)
    rw [h]
    exact congrArg Subtype.val (LinearMap.congr_fun hs (E.rangeRestrict b))
  let T : B →ₗ[K] B := LinearMap.id - Q.comp E
  have hT (b : B) : T b ∈ LinearMap.range D := by
    rw [← whitehead, LinearMap.mem_ker]
    change E (b - Q (E b)) = 0
    rw [map_sub, hEQ, sub_self]
  obtain ⟨r, hr⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  refine ⟨r.comp (T.codRestrict _ hT), Q, ?_⟩
  apply LinearMap.ext
  intro b
  have h : D (r (T.codRestrict _ hT b)) = b - Q (E b) :=
    congrArg Subtype.val (LinearMap.congr_fun hr (T.codRestrict _ hT b))
  change D (r (T.codRestrict _ hT b)) + Q (E b) = b
  rw [h, sub_add_cancel]

end Q473.Whitehead2048
