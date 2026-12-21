import TateGeo139
open CategoryTheory
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Cad.LevelThree
open Matrix

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))

theorem pointStabilizerB5 (m : ℕ) (x : division U.variety.Points m) :
    MulAction.stabilizer (Gal L) x.val =
      (MulAction.stabilizer (Gal K) (residueLevel138 U m x).val).comap
        (residueRestriction K L) := by
  ext s
  change s • x.val = x.val ↔
    (show Gal K from residueRestriction K L s) • residuePointEquiv U x.val =
      residuePointEquiv U x.val
  rw [← residuePointEquiv_smul, (residuePointEquiv U).injective.eq_iff]

theorem restrictedPointsB5 (H : Subgroup (Gal L)) (m : ℕ)
    (x : division U.variety.Points m) :
    H.map (residueRestriction K L) ≤
      MulAction.stabilizer (Gal K) (residueLevel138 U m x).val ↔
      ∀ s ∈ H, s • x.val = x.val := by
  constructor
  · intro h s hs
    apply (residuePointEquiv U).injective
    rw [residuePointEquiv_smul]
    exact h (show residueRestriction K L s ∈ H.map (residueRestriction K L) from ⟨s, hs, rfl⟩)
  · intro h t ht
    obtain ⟨s, hs, rfl⟩ := ht
    change (show Gal K from residueRestriction K L s) • residuePointEquiv U x.val =
      residuePointEquiv U x.val
    have hh : (show Gal L from s) ∈ MulAction.stabilizer (Gal L) x.val := h s hs
    rw [pointStabilizerB5 U m x] at hh
    exact hh

theorem levelStabilizerB5 (m : ℕ) :
    (⨅ x : division U.variety.Points m, MulAction.stabilizer (Gal L) x.val) =
      (⨅ y : division A.Points m, MulAction.stabilizer (Gal K) y.val).comap
        (residueRestriction K L) := by
  ext s
  change s ∈ (⨅ x : division U.variety.Points m, MulAction.stabilizer (Gal L) x.val) ↔
    (show Gal K from residueRestriction K L s) ∈
      (⨅ y : division A.Points m, MulAction.stabilizer (Gal K) y.val)
  rw [Subgroup.mem_iInf, Subgroup.mem_iInf]
  exact (residueFixed138 U s m).symm

theorem restrictedFrameB5 {g p : ℕ} [Fact p.Prime] (analytic : GeometricUniformisation)
    {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (A : AbelianVariety K) (dim : A.dim = 8*g)
    {X Y : AbelianVariety L} (P : BinaryProduct X Y) (W : FinitePower P.variety 4)
    (i : W.variety.obj ≅ (Over.pullback (residueSpecMap K L)).obj A.obj)
    (law : ∀ T (x y : W.variety.sections T), fiberSections52A1 A W.variety i T (x + y) =
      fiberSections52A1 A W.variety i T x + fiberSections52A1 A W.variety i T y)
    (b : ↥(division X.Points 3) →+ ↥(division Y.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure L)))
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    {r : ℕ} (e : (Fin r → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    (H : Subgroup (Gal L)) :
    ∀ s ∈ H, ((∀ x : division A.Points 3,
      (show Gal K from residueRestriction K L s) • x.val =
        x.val) ↔
      ∀ i j : Fin r, ∀ y : division W.variety.Points 3,
        y.val = s • (e (Pi.single i 1)).val →
        geo89Incl (AlgebraicClosure L) 3 (geo72Pair P W 3 b y (e (Pi.single j 1))) =
        geo89Incl (AlgebraicClosure L) 3
          (geo72Pair P W 3 b (e (Pi.single i 1)) (e (Pi.single j 1)))) := by
  obtain ⟨_, _, _, fixed⟩ := fiber_frame_image139 (p := p) analytic A dim P W i law b left right e
  exact fun s _ => fixed s

end Q473Plus.Effect.RankTables



