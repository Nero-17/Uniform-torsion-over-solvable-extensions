import Mathlib
import s06_17351

open scoped TensorProduct
open Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.Variety
open Q473.Comparison17351

namespace Q473.TateGram2342

noncomputable def gram {R J I : Type*} [CommRing R] [Fintype J]
    (M : I → Matrix J J R) : Matrix I I R :=
  Matrix.of fun a b => Matrix.trace (M a * M b)

theorem gram_det {R J I : Type*} [CommRing R] [Fintype J]
    [Fintype I] [DecidableEq I] (M : I → Matrix J J ℤ) :
    (gram (fun j => (M j).map (Int.castRingHom R))).det =
      Int.castRingHom R (gram M).det := by
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext a b
  change Matrix.trace ((M a).map (Int.castRingHom R) * (M b).map (Int.castRingHom R)) =
    Int.castRingHom R (Matrix.trace (M a * M b))
  rw [AddMonoidHom.map_trace, Matrix.map_mul]

variable {g d : ℕ} {i : Member g d} {H : Type} [AddCommGroup H]
    {ρ : MemberOrder i →+* Module.End ℤ H}
    (D : TorusAction i ρ) (p : ℕ) [Fact p.Prime]
    {I : Type*} [Fintype I] [DecidableEq I] (f : I → MemberOrder i)

theorem tate_gram (E : (ℤ_[p] ⊗[ℤ] H) ≃+ tower1735 p i.variety.Points)
    (hE : ∀ (u : MemberOrder i) x y, (∀ n, (E y).val n = u.val ((E x).val n)) ↔
      ∀ n : ℕ, ((matrixAction ρ D.basis u).map (Int.castRingHom (ZMod (p^n)))).mulVec
        (red1735 (latticeBasis D) n x) = red1735 (latticeBasis D) n y)
    (T : I → Module.End ℤ_[p] (ℤ_[p] ⊗[ℤ] H))
    (hT : ∀ j x n, (E (T j x)).val n = (f j).val ((E x).val n)) :
    let b := (latticeBasis D).baseChange ℤ_[p]
    let M := fun j => matrixAction ρ D.basis (f j)
    let U := fun j => LinearMap.toMatrix b b (T j)
    (∀ j, U j = (M j).map (Int.castRingHom ℤ_[p])) ∧
      (gram U).det = Int.castRingHom ℤ_[p] (gram M).det := by
  intro b M U
  have h (j : I) : U j = (M j).map (Int.castRingHom ℤ_[p]) := by
    apply Matrix.ext
    intro a c
    change LinearMap.toMatrix b b (T j) a c = Int.castRingHom ℤ_[p] (M j a c)
    rw [LinearMap.toMatrix_apply]
    apply padic_ext_positive
    intro n _
    have hn := congrFun ((hE (f j) (b c) (T j (b c))).mp (hT j (b c)) n) a
    change ((M j).map (Int.castRingHom (ZMod (p^n)))).mulVec
      (fun l => PadicInt.toZModPow n (b.equivFun (b c) l)) a =
      PadicInt.toZModPow n (b.equivFun (T j (b c)) a) at hn
    change PadicInt.toZModPow n (b.equivFun (T j (b c)) a) = _
    rw [← hn]
    simp [Matrix.mulVec, dotProduct, Module.Basis.equivFun_self, apply_ite]
  refine ⟨h, ?_⟩
  rw [show U = fun j => (M j).map (Int.castRingHom ℤ_[p]) from funext h]
  exact gram_det M

theorem comparison_gram :
    ∃ (E : (ℤ_[p] ⊗[ℤ] H) ≃+ tower1735 p i.variety.Points)
      (T : I → Module.End ℤ_[p] (ℤ_[p] ⊗[ℤ] H)),
      (∀ x n, (E x).val n = points D p n (red1735 (latticeBasis D) n x)) ∧
      (∀ j x n, (E (T j x)).val n = (f j).val ((E x).val n)) ∧
      let b := (latticeBasis D).baseChange ℤ_[p]
      let M := fun j => matrixAction ρ D.basis (f j)
      let U := fun j => LinearMap.toMatrix b b (T j)
      (∀ j, U j = (M j).map (Int.castRingHom ℤ_[p])) ∧
        (gram U).det = Int.castRingHom ℤ_[p] (gram M).det := by
  obtain ⟨E, hpoints, _, hE⟩ := Q473.Comparison17351.comparison D p
  let b := (latticeBasis D).baseChange ℤ_[p]
  let M := fun j => matrixAction ρ D.basis (f j)
  let T := fun j => (LinearMap.toMatrix b b).symm ((M j).map (Int.castRingHom ℤ_[p]))
  have hT : ∀ j x n, (E (T j x)).val n = (f j).val ((E x).val n) := by
    intro j x
    apply (hE (f j) x (T j x)).mpr
    intro n
    have he := LinearMap.toMatrix_mulVec_repr b b (T j) x
    unfold T at he
    rw [LinearEquiv.apply_symm_apply] at he
    funext a
    have ha := congrArg (PadicInt.toZModPow n) (congrFun he a)
    rw [RingHom.map_mulVec] at ha
    change ((M j).map (Int.castRingHom (ZMod (p^n)))).mulVec
      (PadicInt.toZModPow n ∘ (b.repr x : _ → ℤ_[p])) a =
      PadicInt.toZModPow n (b.repr (T j x) a)
    have hm : ((M j).map (Int.castRingHom ℤ_[p])).map (PadicInt.toZModPow n) =
        (M j).map (Int.castRingHom (ZMod (p^n))) := by
      ext r s
      simp
    rw [hm] at ha
    exact ha
  exact ⟨E, T, hpoints, hT, tate_gram D p f E hE T hT⟩

end Q473.TateGram2342
