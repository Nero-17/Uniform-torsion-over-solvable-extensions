import FamilyStalk

open AlgebraicGeometry CategoryTheory

namespace Cartier473

theorem clearFamilyDenominator {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    (K : Ideal R) (s : R)
    (hs : algebraMap R S s ∈ Ideal.map (algebraMap R S) K) :
    ∃ t : M, (t : R) * s ∈ K := by
  let D : Ideal S :=
    { carrier := {z | ∃ b : M, ∃ a ∈ K, z * algebraMap R S (b : R) = algebraMap R S a}
      zero_mem' := ⟨1, 0, K.zero_mem, by simp⟩
      add_mem' := by
        rintro x y ⟨b, a, ha, h⟩ ⟨d, c, hc, k⟩
        refine ⟨b * d, a * (d : R) + c * (b : R),
          K.add_mem (K.mul_mem_right _ ha) (K.mul_mem_right _ hc), ?_⟩
        simp only [Submonoid.coe_mul, map_mul, map_add, ← h, ← k]
        ring
      smul_mem' := by
        rintro x y ⟨b, a, ha, h⟩
        obtain ⟨⟨c, d⟩, k⟩ := IsLocalization.surj M x
        change x * algebraMap R S (d : R) = algebraMap R S c at k
        refine ⟨d * b, c * a, K.mul_mem_left _ ha, ?_⟩
        simp only [smul_eq_mul, Submonoid.coe_mul, map_mul, ← h, ← k]
        ring }
  have sub : Ideal.map (algebraMap R S) K ≤ D := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    exact ⟨1, a, ha, by simp⟩
  obtain ⟨b, a, ha, h⟩ := sub hs
  rw [← map_mul] at h
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M S).mp h
  refine ⟨c * b, ?_⟩
  change ((c : R) * (b : R)) * s ∈ K
  rw [mul_assoc, mul_comm (b : R) s, hc]
  exact K.mul_mem_left _ ha

theorem familyStalkExtOfLocalization {X : Scheme.{0}} (I J : X.IdealSheafData)
    (points : ∀ (V : X.affineOpens) (m : Ideal Γ(X, V.1)) (_ : m.IsMaximal),
      ∃ x : X, ∃ hx : x ∈ V.1,
        letI := (X.presheaf.germ V.1 x hx).hom.toAlgebra
        ∃ M : Submonoid Γ(X, V.1), (∀ t : M, (t : Γ(X, V.1)) ∉ m) ∧
          IsLocalization M (X.presheaf.stalk x))
    (test : ∀ x : X, ∃ U : X.affineOpens, ∃ hx : x ∈ U.1,
      Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) =
      Ideal.map (X.presheaf.germ U.1 x hx).hom (J.ideal U)) :
    I = J := by
  refine familyStalkExt I J ?_ test
  intro V m hm
  obtain ⟨x, hx, M, outside, loc⟩ := points V m hm
  letI := (X.presheaf.germ V.1 x hx).hom.toAlgebra
  letI : IsLocalization M (X.presheaf.stalk x) := loc
  refine ⟨x, hx, ?_⟩
  intro K s hs
  obtain ⟨t, ht⟩ := clearFamilyDenominator (S := X.presheaf.stalk x) M K s hs
  exact ⟨t, outside t, ht⟩

end Cartier473
