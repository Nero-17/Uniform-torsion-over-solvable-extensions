import Kummer473LocalizedMarkedBranch2548

namespace Q473.Kummer473
open Polynomial
open scoped Classical

theorem localizedBranchIndicator2548 {A : Type} [CommRing A] [IsDomain A]
    (M : Submonoid A[X]) (hm : ∀ m : M, constantCoeff (m : A[X]) ≠ 0)
    {B : Type} [CommRing B] [IsDomain B] [Algebra A[X] B] [IsLocalization M B]
    (D : Subring B) {ι : Type} (σ : ι → B ≃+* B)
    (hD : ∀ z : B, z ∈ D ↔ ∀ i, σ i z = z)
    (x : D) (e : ℕ) (he : 0 < e) (hx : (x : B) = (algebraMap A[X] B X)^e)
    (marked : Ideal D → Prop) :
    ∃ P : Ideal D, (P.IsPrime ∧ x ∈ P ∧
      ∀ J : Ideal D, J.IsPrime → x ∈ J → J ≤ P → P ≤ J) ∧
      ∃ E : D, (E ∉ P ↔ marked P) ∧
        Ideal.Quotient.mk (Ideal.span {x}) E =
          (if marked P then 1 else 0) ∧
        ∀ [hP : P.IsPrime], ∃ a : Localization.AtPrime P,
          Ideal.map (algebraMap D (Localization.AtPrime P))
            (Ideal.span {x} ⊔ Ideal.span {1 - E}) = Ideal.span {a} ∧
          Function.Injective (fun z => a * z) ∧
          (marked P → a = algebraMap D (Localization.AtPrime P) x) := by
  obtain ⟨P, hp, huniq⟩ := (localizedCoordinateMinimal473 M hm D σ hD x e he hx).2
  let m : D ⧸ Ideal.span ({x} : Set D) := if marked P then 1 else 0
  have hid : m * m = m := by
    by_cases h : marked P <;> simp [m, h]
  obtain ⟨E, heq, Q, hQ, _⟩ :=
    localizedMarkedBranch2548 M hm D σ hD x e he hx m hid
  have hQP : Q = P := huniq _ hQ.1
  subst Q
  have hs : Ideal.span {x} ≤ P := by
    apply Ideal.span_le.mpr
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hp.2.1
  have hmark : E ∉ P ↔ marked P := by
    by_cases h : marked P
    · have hmem : 1 - E ∈ Ideal.span ({x} : Set D) := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [map_sub, map_one, heq]
        simp [m, h]
      refine ⟨fun _ => h, fun _ hE => ?_⟩
      have hone := P.add_mem (hs hmem) hE
      rw [sub_add_cancel] at hone
      apply hp.1.ne_top
      apply top_unique
      intro z _
      simpa only [mul_one] using P.mul_mem_left z hone
    · have hmem : E ∈ Ideal.span ({x} : Set D) := by
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        simpa only [m, if_neg h] using heq
      exact ⟨fun hn => (hn (hs hmem)).elim, fun hm => (h hm).elim⟩
  refine ⟨P, hp, E, hmark, heq, ?_⟩
  intro hP
  obtain ⟨a, ha, hi, hval⟩ := @hQ.2 hP
  exact ⟨a, ha, hi, fun h => hval (hmark.mpr h)⟩

end Q473.Kummer473
