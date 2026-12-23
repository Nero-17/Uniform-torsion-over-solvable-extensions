import Mathlib

namespace Q473.S11.RelativeIdeal2701
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (Λ : Submodule ℤ V) (m : LieSubalgebra ℚ (Module.End ℚ V)) (a : LieIdeal ℚ m)

def inclusion : m →ₗ[ℚ] Module.End ℚ V where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def W : Submodule ℚ (Module.End ℚ V) := a.toSubmodule.map (inclusion m)

def preserving : Submodule ℤ (Module.End ℚ V) where
  carrier := {f | ∀ x ∈ Λ, f x ∈ Λ}
  zero_mem' := fun _ _ => Λ.zero_mem
  add_mem' := fun hf hg x hx => Λ.add_mem (hf x hx) (hg x hx)
  smul_mem' := fun c _ hf x hx => Λ.smul_mem c (hf x hx)

def I : Submodule ℤ (Module.End ℚ V) :=
  (W m a).restrictScalars ℤ ⊓ preserving Λ

theorem comm_W {f g : Module.End ℚ V} (hf : f ∈ W m a) (hg : g ∈ W m a) :
    f.comp g - g.comp f ∈ W m a := by
  obtain ⟨x, hx, rfl⟩ := hf
  obtain ⟨y, hy, rfl⟩ := hg
  refine ⟨⁅x, y⁆, a.lie_mem (x := x) (m := y) hy, ?_⟩
  change ⁅x.val, y.val⁆ = x.val.comp y.val - y.val.comp x.val
  exact Ring.lie_def _ _

theorem comm_I {f g : Module.End ℚ V} (hf : f ∈ I Λ m a) (hg : g ∈ I Λ m a) :
    f.comp g - g.comp f ∈ I Λ m a :=
  ⟨comm_W m a hf.1 hg.1, fun x hx =>
    Λ.sub_mem (hf.2 _ (hg.2 x hx)) (hg.2 _ (hf.2 x hx))⟩

theorem unique_lift (f : I Λ m a) :
    ∃! x : a, inclusion m x.val = f.val := by
  have hf : f.val ∈ W m a := f.property.1
  obtain ⟨x, hx, he⟩ := hf
  refine ⟨⟨x, hx⟩, he, ?_⟩
  intro y hy
  apply Subtype.ext
  apply Subtype.ext
  exact hy.trans he.symm

theorem conjugation (e : V ≃ₗ[ℚ] V) (σ : m ≃ₗ⁅ℚ⁆ m)
    (compat : ∀ x : m, inclusion m (σ x) = e.conj (inclusion m x))
    (stable : ∀ x : m, σ x ∈ a ↔ x ∈ a)
    (forward : ∀ x ∈ Λ, e x ∈ Λ) (backward : ∀ x ∈ Λ, e.symm x ∈ Λ) :
    ∃ E : I Λ m a ≃ₗ[ℤ] I Λ m a, ∀ f, (E f).val = e.conj f.val := by
  have maps (f : I Λ m a) : e.conj f.val ∈ I Λ m a := by
    obtain ⟨x, hx, _⟩ := unique_lift Λ m a f
    refine ⟨⟨σ x.val, (stable _).mpr x.property, ?_⟩,
      fun t ht => forward _ (f.property.2 _ (backward t ht))⟩
    rw [compat, hx]
  let F : I Λ m a →ₗ[ℤ] I Λ m a :=
    { toFun := fun f => ⟨e.conj f.val, maps f⟩
      map_add' := fun f g => Subtype.ext (map_add e.conj f.val g.val)
      map_smul' := fun c f => Subtype.ext (map_zsmul e.conj c f.val) }
  refine ⟨LinearEquiv.ofBijective F ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro f g h
    apply Subtype.ext
    apply e.conj.injective
    exact congrArg (fun z : I Λ m a => z.val) h
  · intro f
    obtain ⟨x, hx, _⟩ := unique_lift Λ m a f
    let y := σ.symm x.val
    have hy : σ y = x.val := σ.apply_symm_apply _
    have ha : y ∈ a := (stable y).mp (by rw [hy]; exact x.property)
    have he : e.conj (inclusion m y) = f.val := by rw [← compat, hy, hx]
    have hp : inclusion m y ∈ preserving Λ := by
      intro t ht
      have ht' := backward _ (f.property.2 _ (forward t ht))
      rw [← he] at ht'
      change e.symm (e (inclusion m y (e.symm (e t)))) ∈ Λ at ht'
      simpa only [LinearEquiv.symm_apply_apply] using ht'
    exact ⟨⟨inclusion m y, ⟨⟨y, ha, rfl⟩, hp⟩⟩, Subtype.ext he⟩

end Q473.S11.RelativeIdeal2701
