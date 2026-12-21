import TateGeo108
import TateGeo104

namespace Q473Plus.Cad.LevelThree
variable {L : Type} [Field L] {p : ℕ} [Fact p.Prime]

noncomputable def rootAction128 (σ : L ≃+* L) (p n : ℕ) :
    Additive (rootsOfUnity (p^n) L) →+ Additive (rootsOfUnity (p^n) L) := by
  let f := Units.map σ.toRingHom.toMonoidHom
  let g : ↥(rootsOfUnity (p^n) L) →* ↥(rootsOfUnity (p^n) L) :=
    { toFun := fun z => ⟨f z.val, by
        change (f z.val) ^ (p^n) = 1
        rw [← map_pow, show z.val ^ (p^n) = 1 from z.property, map_one]⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b => Subtype.ext (map_mul f a.val b.val) }
  exact { toFun := fun z => Additive.ofMul (g z.toMul)
          map_zero' := congrArg Additive.ofMul (map_one g)
          map_add' := fun a b => congrArg Additive.ofMul (map_mul g a.toMul b.toMul) }

theorem rootAction128_change (σ : L ≃+* L)
    (old new : ∀ n : ℕ, ZMod (p^n) ≃+ Additive (rootsOfUnity (p^n) L))
    (n : ℕ) (z : Additive (rootsOfUnity (p^n) L)) :
    (new n).symm (rootAction128 σ p n z) =
      (old n).symm (rootAction128 σ p n (old n 1)) * (new n).symm z := by
  have h := Q473Plus.root_equiv81 (old n) (rootAction128 σ p n)
    ((old n).symm (rootAction128 σ p n (old n 1)))
    ((old n).apply_symm_apply _).symm z
  rw [root_change108 old new n (rootAction128 σ p n z), root_change108 old new n z, h,
    mul_left_comm]

theorem rootAction128_down (σ : L ≃+* L) (n : ℕ)
    (z : Additive (rootsOfUnity (p^(n+1)) L)) :
    rootDown91 p n (rootAction128 σ p (n+1) z) =
      rootAction128 σ p n (rootDown91 p n z) := by
  apply congrArg Additive.ofMul
  apply Subtype.ext
  exact (map_pow (Units.map σ.toRingHom.toMonoidHom) z.toMul.val p).symm

theorem generator_exponent128 [IsAlgClosed L] (σ : L ≃+* L)
    (z : L) (hz : z ^ p = 1) (hne : z ≠ 1) :
    ∃ u : (n : ℕ) → ↥(rootsOfUnity (p^(n+1)) L),
      ((u 0).val : L) = z ∧
      (∀ n, IsPrimitiveRoot ((u n).val : L) (p^(n+1))) ∧
      ∀ e : ∀ n : ℕ, ZMod (p^(n+1)) ≃+ Additive (rootsOfUnity (p^(n+1)) L),
        (∀ n, e n 1 = Additive.ofMul (u n)) → ∀ n,
        (e n).symm (rootAction128 σ p (n+1) (e n 1)) =
          ZMod.castHom (pow_dvd_pow p (Nat.le_succ (n+1))) (ZMod (p^(n+1)))
            ((e (n+1)).symm (rootAction128 σ p (n+1+1) (e (n+1) 1))) := by
  obtain ⟨u, h0, prim, step⟩ := compatibleGenerators104 z hz hne
  refine ⟨u, h0, prim, ?_⟩
  intro e he n
  have h : rootDown91 p (n+1) (e (n+1) 1) = e n 1 := by
    rw [he, he, step]
  have t := rootCoordinates91 p (n+1) (e (n+1)) (e n) h
    (rootAction128 σ p (n+1+1) (e (n+1) 1))
  rw [rootAction128_down, h] at t
  exact t

end Q473Plus.Cad.LevelThree
