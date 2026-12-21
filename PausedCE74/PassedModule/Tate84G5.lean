import Tate80F5
import Mathlib

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

variable {K : Type} [Field K] (A : AbelianVariety K) {r : ℕ}

noncomputable def change84G5 (x : ((Fin r → ZMod 3) ≃+ (division A.Points 3))) (g : AddAut (Fin r → ZMod 3)) : ((Fin r → ZMod 3) ≃+ (division A.Points 3)) := g.trans x

theorem uniqueChange84G5 (x y : ((Fin r → ZMod 3) ≃+ (division A.Points 3))) :
    ∃! g : AddAut (Fin r → ZMod 3), change84G5 A x g = y := by
  refine ⟨y.trans x.symm, ?_, ?_⟩
  · apply AddEquiv.ext
    intro v
    exact x.apply_symm_apply (y v)
  · intro g hg
    apply AddEquiv.ext
    intro v
    apply x.injective
    exact (congrArg (fun z : ((Fin r → ZMod 3) ≃+ (division A.Points 3)) => z v) hg).trans (x.apply_symm_apply (y v)).symm

theorem orbit84G5 (x : ((Fin r → ZMod 3) ≃+ (division A.Points 3))) : Function.Bijective (change84G5 A x) := by
  constructor
  · intro g h eq
    apply AddEquiv.ext
    intro v
    exact x.injective (congrArg (fun z : ((Fin r → ZMod 3) ≃+ (division A.Points 3)) => z v) eq)
  · intro y
    exact (uniqueChange84G5 A x y).exists

variable {Y B : Type*} (q : Y → B) (b : B)
    (t : Y → AddAut (Fin r → ZMod 3) → Y) (stable : ∀ y g, q (t y g) = q y)
    (x : ((Fin r → ZMod 3) ≃+ (division A.Points 3))) (f : ((Fin r → ZMod 3) ≃+ (division A.Points 3)) → Y) (liesOver : ∀ a, q (f a) = b)
    (hy : Function.Bijective (fun g : AddAut (Fin r → ZMod 3) =>
      (⟨t (f x) g, (stable (f x) g).trans (liesOver x)⟩ : {y : Y // q y = b})))
    (hf : ∀ a g, f (change84G5 A a g) = t (f a) g)

include stable liesOver hy hf in
theorem fiber84G5 :
    ∃ u : ((Fin r → ZMod 3) ≃+ (division A.Points 3)) ≃ {y : Y // q y = b},
      (∀ a, (u a).val = f a) ∧
      (∀ a, u.symm ⟨f a, liesOver a⟩ = a) ∧
      (∀ g, u.symm ⟨t (f x) g, (stable (f x) g).trans (liesOver x)⟩ = g.trans x) := by
  let F := fun a : ((Fin r → ZMod 3) ≃+ (division A.Points 3)) =>
    (⟨f a, liesOver a⟩ : {y : Y // q y = b})
  have link (g : AddAut (Fin r → ZMod 3)) :
      F (change84G5 A x g) =
        ⟨t (f x) g, (stable (f x) g).trans (liesOver x)⟩ := Subtype.ext (hf x g)
  have bij : Function.Bijective F := by
    constructor
    · intro a b hab
      obtain ⟨g, rfl⟩ := (orbit84G5 A x).2 a
      obtain ⟨h, rfl⟩ := (orbit84G5 A x).2 b
      exact congrArg (change84G5 A x) (hy.1 ((link g).symm.trans (hab.trans (link h))))
    · intro y
      obtain ⟨g, hg⟩ := hy.2 y
      exact ⟨change84G5 A x g, (link g).trans hg⟩
  let u := Equiv.ofBijective F bij
  refine ⟨u, fun _ => rfl, fun a => u.symm_apply_apply a, ?_⟩
  intro g
  apply u.injective
  rw [u.apply_symm_apply]
  exact Subtype.ext (hf x g).symm

end Q473Plus.Effect.RankTables





