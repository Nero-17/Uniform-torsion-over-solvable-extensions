import Q473Plus.Lie.BlockChange
import s09_2286_integral_pivot

namespace Q473Plus.Lie.Nearby
open Matrix IsLocalRing

/-- For s09_2286_1 use the very P,Q,σ from actual_mult, the chosen block
X and the two integral arrays from normalize, with its same pivot a,d and
denominator c. The repeated and outer product identities descend separately. -/
theorem normalize_join473 {V L ι T : Type} [CommRing V] [IsDomain V] [IsLocalRing V]
    [Field L] [Algebra V L] [IsFractionRing V L] [Fintype ι]
    (P Q : Matrix ι ι L) (σ : T → Matrix ι ι L) (X : T)
    (rep : CommonRepeated (fun t => P * σ t * Q))
    (w u : ι → L) (c : L) (hc : c ≠ 0) (A B : Matrix ι ι V)
    (hA : ∀ i j, algebraMap V L (A i j) = (P * σ X * Q) i j / c)
    (hB : ∀ i j, algebraMap V L (B i j) = (P * vecMulVec w u * Q) i j / c)
    (red : ∀ i j, residue V (A i j) = residue V (B i j))
    (a d : ι) (ha : A a d = 1) (hb : residue V (B a d) = 1) : False := by
  have unit : IsUnit (B a d) :=
    (residue_ne_zero_iff_isUnit _).mp (by rw [hb]; exact one_ne_zero)
  have mat : B.map (algebraMap V L) = c⁻¹ • (P * vecMulVec w u * Q) := by
    ext i j
    rw [Matrix.map_apply, hB, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
  obtain ⟨x,y,_,fac,_,_⟩ := integral_pivot473 B P Q w u c hc mat a d unit (residue V)
  have zero (i j : ι) (h : (P * σ X * Q) i j = 0) : A i j = 0 := by
    apply IsFractionRing.injective V L
    rw [hA, h, zero_div, map_zero]
  rcases rep a d with hz | ⟨k,l,hr⟩
  · exact one_ne_zero (ha.symm.trans (zero a d (hz X)))
  · obtain ⟨he,h₁,h₂⟩ := hr X
    change (P * σ X * Q) k l = (P * σ X * Q) a d at he
    have eq : A k l = A a d := by
      apply IsFractionRing.injective V L
      rw [hA, hA, he]
    have minor : residue V (B a d) * residue V (B k l) =
        residue V (B a l) * residue V (B k d) := by
      change B.map (residue V) a d * B.map (residue V) k l =
        B.map (residue V) a l * B.map (residue V) k d
      rw [fac]
      simp only [vecMulVec_apply]
      ring
    rw [hb, ← red k l, eq, ha, map_one, ← red a l, zero a l h₁, map_zero,
      ← red k d, zero k d h₂, map_zero, one_mul, zero_mul] at minor
    exact one_ne_zero minor

end Q473Plus.Lie.Nearby
