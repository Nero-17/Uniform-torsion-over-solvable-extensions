import MainChosenFrames934
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false

theorem factorRegularPowers934 {L F J : Type} [Field L] [Field F] [Algebra L F]
    (A : J → Subalgebra L F) (h t : J → Fˣ) (p : Fˣ) (e : ℕ)
    (hp : ∀ j, (p : F)⁻¹ * chartFactor h t (1,0) j ∈ A j)
    (s : F) (hs : s ≠ 0) (reg : ∀ j, s * chartFactor h t (-1,e) j ∈ A j)
    (k : ℕ) :
    ∃ b : F, b ≠ 0 ∧ ∀ j, b * chartFactor h t (-1,e+k*e) j ∈ A j := by
  have pure (j : J) : (s * (p : F)⁻¹) * ((t j : F) ^ e) ∈ A j := by
    have a := (A j).mul_mem (reg j) (hp j)
    have eq : s * chartFactor h t (-1,e) j * ((p : F)⁻¹ * chartFactor h t (1,0) j) =
        (s * (p : F)⁻¹) * ((t j : F) ^ e) := by
      simp [chartFactor]
      <;> field_simp [Units.ne_zero (h j)]
      <;> ring
    rwa [eq] at a
  refine ⟨s * (s * (p : F)⁻¹)^k,mul_ne_zero hs (pow_ne_zero k
    (mul_ne_zero hs (inv_ne_zero p.ne_zero))),?_⟩
  intro j
  have a := (A j).mul_mem (reg j) ((A j).pow_mem (pure j) k)
  have eq : s * chartFactor h t (-1,e) j * ((s * (p : F)⁻¹) * ((t j : F)^e))^k =
      s * (s * (p : F)⁻¹)^k * chartFactor h t (-1,e+k*e) j := by
    have fac (n : ℕ) : chartFactor h t (-1,(n : ℤ)) j =
        (h j : F)⁻¹ * (t j : F)^n := by simp [chartFactor]
    have facSum : chartFactor h t (-1,e+k*e) j =
        (h j : F)⁻¹ * (t j : F)^(e+k*e : ℕ) := by
      simpa only [Nat.cast_add, Nat.cast_mul] using fac (e+k*e)
    rw [fac e, facSum, pow_add, Nat.mul_comm k e, pow_mul, mul_pow]
    ring
  rwa [eq] at a

theorem frameRegularPowers934 {L I : Type} [Field L] [Fintype I]
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of L)) (g : X ⟶ projective I)
    (F : CanonicalFrames934 π g) (e : ℕ) (reg : frameRegular934 π g F e) (k : ℕ) :
    frameRegular934 π g F (e+k*e) := by
  classical
  letI := F.ne
  letI := baseField π
  let h := fun j => pivots g (F.idx j)
  let t := Classical.choose (atlas_frame_normalize_of_iso F.U F.D F.f F.hp F.i h)
  let d := (Fintype.equivFin (live g)).symm
  obtain ⟨s,hs,hr⟩ := reg
  exact factorRegularPowers934 (fun j => imageRing π (F.U j)) h t
    (pivots g (d (d.symm (F.idx F.i)))) e
    (projective_tuple_regular π F.U g F.idx F.sub t d (d.symm (F.idx F.i))) s hs hr k

#print axioms frameRegularPowers934
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
