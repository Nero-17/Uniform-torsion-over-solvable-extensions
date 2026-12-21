import TateGeo139
import TateGeo7
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree

theorem crossFrame65A6
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    {H : Type} [AddCommGroup H] (e : H ≃+ ↥(division U.variety.Points 3))
    (f : H ≃+ ↥(division A.Points 3)) (s : Gal L) :
    let u : Equiv.Perm H := ((e.trans (residueLevel138 U 3)).trans f.symm).toEquiv
    geo7Rep A f (residueRestriction K L s) = u * geo7Rep U.variety e s * u⁻¹ := by
  let u : Equiv.Perm H := ((e.trans (residueLevel138 U 3)).trans f.symm).toEquiv
  change geo7Rep A f (residueRestriction K L s) = u * geo7Rep U.variety e s * u⁻¹
  apply Equiv.ext
  intro w
  obtain ⟨v, rfl⟩ := u.surjective w
  change geo7Rep A f (residueRestriction K L s) (u v) =
    u (geo7Rep U.variety e s (u.symm (u v)))
  rw [u.symm_apply_apply]
  apply f.injective
  apply Subtype.ext
  change (f (geo7Perm A f (residueRestriction K L s)
    (f.symm (residueLevel138 U 3 (e v))))).val =
    (f (f.symm (residueLevel138 U 3 (e (geo7Perm U.variety e s v))))).val
  refine (geo7_apply A f (residueRestriction K L s)
    (f.symm (residueLevel138 U 3 (e v)))).trans ?_
  rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  change (show Gal K from residueRestriction K L s) • residuePointEquiv U (e v).val =
    residuePointEquiv U (e (geo7Perm U.variety e s v)).val
  rw [← residuePointEquiv_smul]
  exact congrArg (residuePointEquiv U) (geo7_apply U.variety e s v).symm

theorem fiberFixed65A6
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K)
    {X Y : AbelianVariety L} (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (i : W.variety.obj ≅ (Over.pullback (residueSpecMap K L)).obj A.obj)
    (law : ∀ T (x y : W.variety.sections T), fiberSections52A1 A W.variety i T (x + y) =
      fiberSections52A1 A W.variety i T x + fiberSections52A1 A W.variety i T y)
    (b : ↥(division X.Points 3) →+ ↥(division Y.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L)))
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    {r : ℕ} (e : (Fin r → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    (f : (Fin r → ZMod 3) ≃+ ↥(division A.Points 3)) (s : Gal L) :
    let U := fiberModel52A1 A W.variety i law
    let u : Equiv.Perm (Fin r → ZMod 3) :=
      ((e.trans (residueLevel138 U 3)).trans f.symm).toEquiv
    geo7Rep A f (residueRestriction K L s) = u * geo7Rep W.variety e s * u⁻¹ ∧
    (geo7Rep A f (residueRestriction K L s) = 1 ↔
      ∀ j k : Fin r, ∀ y : division W.variety.Points 3,
        y.val = s • (e (Pi.single j 1)).val →
        geo89Incl (AlgebraicClosure L) 3 (geo72Pair P W 3 b y (e (Pi.single k 1))) =
        geo89Incl (AlgebraicClosure L) 3
          (geo72Pair P W 3 b (e (Pi.single j 1)) (e (Pi.single k 1)))) := by
  let U := fiberModel52A1 A W.variety i law
  refine ⟨crossFrame65A6 U e f s, ?_⟩
  refine Iff.trans ?_ ((residueFixed138 U s 3).trans (geo93_galois_fixed P W b left right e s))
  constructor
  · intro h x
    obtain ⟨v, rfl⟩ := f.surjective x
    have hv : geo7Perm A f (residueRestriction K L s) v = v :=
      congrArg (fun g : Equiv.Perm (Fin r → ZMod 3) => g v) h
    exact (geo7_apply A f (residueRestriction K L s) v).symm.trans
      (congrArg (fun z => (f z).val) hv)
  · intro h
    apply Equiv.ext
    intro v
    apply f.injective
    exact Subtype.ext ((geo7_apply A f (residueRestriction K L s) v).trans (h _))

end Q473Plus.Effect.RankTables


