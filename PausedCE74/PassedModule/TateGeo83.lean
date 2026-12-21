import TateGeo71

namespace Q473Plus.Cad.Fiber7
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd Q473Plus.Cad.LevelThree Q473Plus.Effect.RankTables

theorem geo83_marking_orbit {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (h : GeometricUniformisation) :
    let f := geo7Rep A (geo12Frame A h)
    let Q := Field.absoluteGaloisGroup K ⧸ f.ker
    let M := Standard A.dim ≃+ ↥(division A.Points 3)
    ∃ act : Q → M → M,
      (∀ m, act 1 m = m) ∧ (∀ a b m, act (a * b) m = act a (act b m)) ∧
      (∀ (σ : Field.absoluteGaloisGroup K) m v,
        (act (QuotientGroup.mk σ) m v).val = σ • (m v).val) ∧
      (∀ m a, act a m = m ↔ a = 1) ∧
      (∀ m, Function.Injective (fun a => act a m)) ∧
      (∀ m, Nat.card (Set.range (fun a => act a m)) = f.ker.index) ∧
      0 < f.ker.index ∧ f.ker.index ≤ Nat.card (Equiv.Perm (Standard A.dim)) := by
  let f := geo7Rep A (geo12Frame A h)
  let Q := Field.absoluteGaloisGroup K ⧸ f.ker
  let M := Standard A.dim ≃+ ↥(division A.Points 3)
  obtain ⟨ψ, faithful, rep, bounds⟩ := geo71_three_torsion_faithful A h
  have add (a : Q) (x y : division A.Points 3) :
      ψ a (x + y) = ψ a x + ψ a y := by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective a
    apply Subtype.ext
    change (ψ (QuotientGroup.mk σ) (x + y)).val =
      (ψ (QuotientGroup.mk σ) x).val + (ψ (QuotientGroup.mk σ) y).val
    rw [rep, rep, rep]
    exact smul_add σ x.val y.val
  let act : Q → M → M := fun a m =>
    m.trans ({ ψ a with map_add' := add a } : ↥(division A.Points 3) ≃+ ↥(division A.Points 3))
  have one (m : M) : act 1 m = m := by
    apply AddEquiv.ext
    intro v
    change ψ 1 (m v) = m v
    rw [map_one]
    rfl
  have inj (m : M) : Function.Injective (fun a => act a m) := by
    intro a b hab
    apply faithful
    apply Equiv.ext
    intro x
    obtain ⟨v, rfl⟩ := m.surjective x
    exact congrArg (fun n : M => n v) hab
  refine ⟨act, one, ?_, ?_, ?_, inj, ?_, bounds⟩
  · intro a b m
    apply AddEquiv.ext
    intro v
    change ψ (a * b) (m v) = ψ a (ψ b (m v))
    rw [map_mul]
    rfl
  · intro σ m v
    exact rep σ (m v)
  · intro m a
    exact ⟨fun ha => inj m (ha.trans (one m).symm), fun ha => by rw [ha, one]⟩
  · intro m
    exact Nat.card_congr (Equiv.ofInjective (fun a => act a m) (inj m)).symm

end Q473Plus.Cad.Fiber7
