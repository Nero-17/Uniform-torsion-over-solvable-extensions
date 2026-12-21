import MainRegularPowers934
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 4500000

theorem commonFrameExponent934 {J : Type} [Fintype J]
    {L I : Type} [Field L] [Fintype I] (X : J → Scheme.{0}) [∀ j, IsIntegral (X j)]
    (π : ∀ j, X j ⟶ Spec (CommRingCat.of L)) (g : ∀ j, X j ⟶ projective I)
    (F : ∀ j, CanonicalFrames934 (π j) (g j))
    (first : ∀ j, ∃ e : ℕ, 0 < e ∧ frameRegular934 (π j) (g j) (F j) e) :
    ∃ m : ℕ, 0 < m ∧ ∀ j, frameRegular934 (π j) (g j) (F j) m := by
  classical
  choose e he reg using first
  let m := ∏ j, e j
  have hm : 0 < m := Finset.prod_pos fun j _ => he j
  refine ⟨m,hm,?_⟩
  intro j
  have hd : e j ∣ m := Finset.dvd_prod_of_mem e (Finset.mem_univ j)
  obtain ⟨k,hk⟩ := hd
  cases k with
  | zero => simp [hk] at hm
  | succ k =>
    have eq : m = e j + k * e j := by rw [hk, Nat.mul_succ, Nat.mul_comm (e j) k, Nat.add_comm]
    rw [eq]
    exact frameRegularPowers934 (π j) (g j) (F j) (e j) (reg j) k

#print axioms commonFrameExponent934
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
