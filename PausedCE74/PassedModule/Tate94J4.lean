import Tate90H4
import TateGeo7

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))


theorem fixedFrame94J4 (s : Gal L)
    (pair : ↥(division A.Points 3) →+
      (↥(division A.Points 3) →+ Additive (rootsOfUnity 3 (AlgebraicClosure K))))
    (sep : Function.Injective pair)
    (e : ZMod 3 ≃+ Additive (rootsOfUnity 3 (AlgebraicClosure K)))
    (act : ↥(division A.Points 3) ≃+ ↥(division A.Points 3))
    (move : ∀ a, (act a).val = (show Gal K from residueRestriction K L s) • a.val)
    (cov : ∀ d a, pair (act d) (act a) =
      rootAction76E4 (residueRestriction K L s) (pair d a))
    {r : ℕ} (hr : 0 < r)
    (f : (Fin (2*r) → ZMod 3) ≃+ ↥(division U.variety.Points 3))
    (hf : ∀ a, geo7Perm U.variety f s a = a) :
    ∀ z : ↥(rootsOfUnity 3 (AlgebraicClosure K)),
      (show Gal K from residueRestriction K L s).toMonoidHom (z.val : AlgebraicClosure K) =
        (z.val : AlgebraicClosure K) := by
  classical
  let basis := f.trans (residueLevel138 U 3)
  let v (i : Fin (2*r)) := basis (Pi.single i 1)
  let test (b : ↥(division A.Points 3) →+ Additive (rootsOfUnity 3 (AlgebraicClosure K)))
      (i : Fin (2*r)) := e.symm (b (v i))
  have ht : Function.Injective test := by
    intro b c h
    apply AddMonoidHom.ext
    intro a
    have expand : a = ∑ i, (basis.symm a i).val • v i := by
      apply basis.symm.injective
      rw [map_sum]
      ext j
      simp [v, map_nsmul, Finset.sum_apply, Pi.single_apply,
        ← Nat.cast_smul_eq_nsmul (R := ZMod 3), smul_eq_mul]
    rw [expand, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_nsmul, map_nsmul, show b (v i) = c (v i) from e.symm.injective (congrFun h i)]
  have onto : Function.Surjective pair := by
    have hinj : Function.Injective (fun x => test (pair (basis x))) :=
      ht.comp (sep.comp basis.injective)
    intro b
    obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj (test b)
    exact ⟨basis x, ht hx⟩
  let dual := AddEquiv.ofBijective pair ⟨sep, onto⟩
  refine fixedFrame90H4 U s dual e act move ?_ hr f hf
  intro d d' hd
  have he : d' = act d := Subtype.ext (hd.trans (move d).symm)
  subst d'
  apply AddMonoidHom.ext
  intro a
  change pair (act d) a = rootAction76E4 (residueRestriction K L s) (pair d (act.symm a))
  simpa only [act.apply_symm_apply] using cov d (act.symm a)

end Q473Plus
