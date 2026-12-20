import TateGeo41
import MetricMarkingFixed

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.Main Q473.ModelBridge Q473.PrimeBridge

variable {K : Type} [Field K] {A B : AbelianVariety K}
  (P : BinaryProduct A B) (W : FinitePower P.variety 4)

theorem f08_coords (m : ℕ) (x : division W.variety.Points m) (j : Fin 4) :
    m • (geo40Product P W x.val j).1 = 0 ∧
    m • (geo40Product P W x.val j).2 = 0 := by
  have h : m • geo40Product P W x.val = 0 := by
    rw [← map_nsmul, show m • x.val = 0 from x.property, map_zero]
  exact ⟨congrArg Prod.fst (congrFun h j), congrArg Prod.snd (congrFun h j)⟩

theorem f08_fixed (s : Field.absoluteGaloisGroup K) (x : W.variety.Points) :
    s • x = x ↔ ∀ j : Fin 4,
      s • (geo40Product P W x j).1 = (geo40Product P W x j).1 ∧
      s • (geo40Product P W x j).2 = (geo40Product P W x j).2 := by
  constructor
  · intro h j
    have eq := geo41Product P W s x j
    rw [h] at eq
    exact ⟨congrArg Prod.fst eq.symm, congrArg Prod.snd eq.symm⟩
  · intro h
    apply (geo40Product P W).injective
    funext j
    rw [geo41Product]
    exact Prod.ext (h j).1 (h j).2

theorem f08_stabilizer (m : ℕ) :
    metricLevelStabilizer W.variety m =
      metricLevelStabilizer A m ⊓ metricLevelStabilizer B m := by
  ext s
  constructor
  · intro hs
    have both (a : A.Points) (b : B.Points) (ha : m • a = 0)
        (hb : m • b = 0) : s • a = a ∧ s • b = b := by
      let y : Fin 4 → A.Points × B.Points := fun _ => (a,b)
      have hy : m • y = 0 := funext fun _ => Prod.ext ha hb
      have hx : m • (geo40Product P W).symm y = 0 := by
        rw [← map_nsmul, hy, map_zero]
      have h := (f08_fixed P W s ((geo40Product P W).symm y)).mp
        (hs ⟨_, hx⟩) 0
      rw [AddEquiv.apply_symm_apply] at h
      exact h
    exact ⟨fun a => (both a.val 0 a.property (nsmul_zero _)).1,
      fun b => (both 0 b.val (nsmul_zero _) b.property).2⟩
  · rintro ⟨ha,hb⟩ x
    apply (f08_fixed P W s x.val).mpr
    intro j
    obtain ⟨h₁,h₂⟩ := f08_coords P W m x j
    exact ⟨ha ⟨_,h₁⟩, hb ⟨_,h₂⟩⟩

end Q473Plus.Effect.RankTables

