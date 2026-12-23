import Mathlib

open scoped unitInterval
namespace Q473.Pi1Onto2751

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]

private theorem close_projected {b c : B} (h : c = b)
    (u : Path b c) (v : Path c b) (γ : Path b b)
    (hu : ∀ t, u t = γ t) (hv : ∀ t, v t = b) :
    (u.trans v).Homotopic γ := by
  subst c
  have e : u = γ := by ext t; exact hu t
  have d : v = Path.refl b := by ext t; exact hv t
  rw [e,d]
  exact Path.Homotopic.trans_refl γ

theorem pi1_onto (p : C(X,B)) (x : X)
    (lift : ∀ (H : C(I × I,B)) (g : C(I,X)), (∀ t, p (g t) = H (0,t)) →
      ∃ L : C(I × I,X), (∀ t, L (0,t) = g t) ∧ ∀ z, p (L z) = H z)
    [PathConnectedSpace {z : X | p z = p x}] :
    Function.Surjective (FundamentalGroup.map p x) := by
  intro a
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  let H : C(I × I,B) := ⟨fun z => γ z.1, γ.continuous.comp continuous_fst⟩
  let g : C(I,X) := ⟨fun _ => x, continuous_const⟩
  obtain ⟨L,hL,hp⟩ := lift H g (fun _ => γ.source.symm)
  let y := L (1,0)
  have hy : p y = p x := (hp (1,0)).trans γ.target
  let u : Path x y := ⟨⟨fun t => L (t,0), by fun_prop⟩, hL 0, rfl⟩
  obtain ⟨v⟩ := PathConnectedSpace.joined
    (⟨y,hy⟩ : {z : X | p z = p x}) ⟨x,rfl⟩
  let w : Path y x := v.map continuous_subtype_val
  have he : ((u.trans w).map p.continuous).Homotopic γ := by
    rw [Path.map_trans]
    exact close_projected hy _ _ γ (fun t => hp (t,0)) (fun t => (v t).property)
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (u.trans w)), ?_⟩
  exact congrArg (fun q : Path.Homotopic.Quotient (p x) (p x) =>
    FundamentalGroup.fromPath q) ((Path.Homotopic.Quotient.eq.mpr he).trans hγ)

end Q473.Pi1Onto2751
#print axioms Q473.Pi1Onto2751.pi1_onto
