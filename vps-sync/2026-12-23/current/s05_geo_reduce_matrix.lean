import s05_three
import s05_geo_absolute_field

namespace Q473
open Module

theorem geo_reduce_matrix {K L : Type*}
    [Field K] [NumberField K] [Field L] [CharZero L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (r g : ℕ) (hr : r ≤ 4 * g ^ 2)
    (ρ : (L ≃ₐ[K] L) →* (Matrix (Fin r) (Fin r) ℤ)ˣ) :
    let F := IntermediateField.fixedField ρ.ker
    finrank ℚ F ≤ finrank ℚ K * 3 ^ (16 * g ^ 4) ∧
      ∀ σ : L ≃ₐ[K] L, (∀ x ∈ F, σ x = x) ↔ ρ σ = 1 := by
  let f : Matrix (Fin r) (Fin r) ℤ →+* Matrix (Fin r) (Fin r) (ZMod 3) :=
    (Int.castRingHom (ZMod 3)).mapMatrix
  let red : ρ.range →* (Matrix (Fin r) (Fin r) (ZMod 3))ˣ :=
    (Units.map f.toMonoidHom).comp ρ.range.subtype
  let entries : (Matrix (Fin r) (Fin r) (ZMod 3))ˣ → Fin r → Fin r → Fin 3 :=
    fun u i j => ⟨(u.val i j).val, ZMod.val_lt _⟩
  refine geo_absolute_field ρ r g hr red entries ?_ ?_
  · intro u v h
    apply Units.ext
    apply Matrix.ext
    intro i j
    apply ZMod.val_injective 3
    exact congrArg Fin.val (congrFun (congrFun h i) j)
  · intro x hx n hn hxn
    let A : Matrix (Fin r) (Fin r) ℤ := x.val.val
    have hA : f A = 1 := congrArg Units.val hx
    have hz : f (A - 1) = 0 := by rw [map_sub, hA, map_one, sub_self]
    have hd : ∀ i j, (3 : ℤ) ∣ (A - 1) i j := by
      intro i j
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((A - 1) i j) 3).mp
      exact congrArg (fun M : Matrix (Fin r) (Fin r) (ZMod 3) => M i j) hz
    choose b hb using hd
    have hdiff : A - 1 = (3 : ℕ) • Matrix.of b := by
      apply Matrix.ext
      intro i j
      rw [Matrix.smul_apply, Matrix.of_apply, nsmul_eq_mul, Nat.cast_ofNat]
      exact hb i j
    apply Subtype.ext
    apply Units.ext
    change A = 1
    apply S05Three.torsion_free A ⟨Matrix.of b, by rw [← hdiff]; abel⟩ n hn
    have hu := congrArg ρ.range.subtype hxn
    rw [map_pow, map_one] at hu
    exact congrArg Units.val hu

end Q473
