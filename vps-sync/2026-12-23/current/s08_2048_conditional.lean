import Mathlib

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
