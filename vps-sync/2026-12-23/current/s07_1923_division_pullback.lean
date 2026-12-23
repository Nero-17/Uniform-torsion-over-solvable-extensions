import Q473.Main.Fixed

namespace Q473.DivisionPullback1923
open Q473.Main
noncomputable section
variable {X : Type*} [AddCommGroup X] {ℓ g r : ℕ} [Fact ℓ.Prime]
  [Module (ZMod ℓ) (division X ℓ)]
  (b : Module.Basis (Fin (2*g)) (ZMod ℓ) (division X ℓ))
  (U : Submodule (ZMod ℓ) (Fin r → Fin (2*g) → ZMod ℓ))

def decode : (Fin r → Fin (2*g) → ZMod ℓ) →+ (Fin r → X) where
  toFun y i := (b.equivFun.symm (y i) : X)
  map_zero' := by
    funext i
    change (b.equivFun.symm 0 : X) = 0
    rw [map_zero]
    rfl
  map_add' y z := by
    funext i
    change (b.equivFun.symm (y i + z i) : X) = (b.equivFun.symm (y i) : X) + (b.equivFun.symm (z i) : X)
    rw [map_add]
    rfl

theorem injective : Function.Injective (decode (r := r) b) := by
  intro y z h
  funext i
  exact b.equivFun.symm.injective (Subtype.ext (congrFun h i))

def W : AddSubgroup (Fin r → X) := U.toAddSubgroup.map (decode b)

theorem mem (x : Fin r → X) :
    x ∈ W b U ↔ ∃ h : x ∈ division (Fin r → X) ℓ,
      (fun i => b.equivFun (⟨x i, show ℓ • x i = 0 from
        congrFun (show ℓ • x = 0 from h) i⟩ : division X ℓ)) ∈ U := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h : decode b y ∈ division (Fin r → X) ℓ := by
      change ℓ • decode b y = 0
      funext i
      exact (b.equivFun.symm (y i)).property
    refine ⟨h, ?_⟩
    change (fun i => b.equivFun (b.equivFun.symm (y i))) ∈ U
    simpa only [LinearEquiv.apply_symm_apply] using (show y ∈ U from hy)
  · rintro ⟨h, hy⟩
    let z : Fin r → division X ℓ := fun i =>
      ⟨x i, congrFun (show ℓ • x = 0 from h) i⟩
    refine ⟨fun i => b.equivFun (z i), hy, ?_⟩
    funext i
    change (b.equivFun.symm (b.equivFun (z i)) : X) = x i
    rw [LinearEquiv.symm_apply_apply]

def equiv : W b U ≃+ U :=
  let f : U →+ W b U :=
    { toFun := fun y => ⟨decode b y.val, y.val, y.property, rfl⟩
      map_zero' := Subtype.ext (map_zero (decode b))
      map_add' := fun y z => Subtype.ext (map_add (decode b) y.val z.val) }
  (AddEquiv.ofBijective f (by
    constructor
    · intro y z h
      exact Subtype.ext (injective b (congrArg Subtype.val h))
    · rintro ⟨x, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩)).symm

theorem decode_mem (y : Fin r → Fin (2*g) → ZMod ℓ) :
    decode b y ∈ W b U ↔ y ∈ U := by
  constructor
  · rintro ⟨z, hz, he⟩
    exact (injective b he) ▸ (show z ∈ U from hz)
  · exact fun h => ⟨y, h, rfl⟩

theorem nonzero : W b U ≠ ⊥ ↔ U ≠ ⊥ := by
  apply not_congr
  constructor
  · intro h
    apply bot_unique
    intro y hy
    have hm := (decode_mem b U y).mpr hy
    rw [h] at hm
    change y = 0
    exact injective b ((show decode b y = 0 from hm).trans (map_zero (decode b)).symm)
  · intro h
    apply bot_unique
    rintro _ ⟨y, hy, rfl⟩
    have h0 : y ∈ U := hy
    rw [h] at h0
    rw [show y = 0 from h0, map_zero]
    exact AddSubgroup.zero_mem _

def restrict (σ : X ≃+ X) (x : division X ℓ) : division X ℓ :=
  ⟨σ x, by
    change ℓ • σ (x : X) = 0
    rw [← map_nsmul, show ℓ • (x : X) = 0 from x.property, map_zero]⟩

def columns (σ : X ≃+ X) (y : Fin r → Fin (2*g) → ZMod ℓ) :=
  fun i => b.equivFun (restrict σ (b.equivFun.symm (y i)))

theorem stable (σ : X ≃+ X) :
    (∀ x ∈ W b U, (fun i => σ (x i)) ∈ W b U) ↔
    (∀ y ∈ U, columns b σ y ∈ U) := by
  have act (y : Fin r → Fin (2*g) → ZMod ℓ) :
      decode b (columns b σ y) = fun i => σ (decode b y i) := by
    funext i
    change (b.equivFun.symm (b.equivFun (restrict σ (b.equivFun.symm (y i)))) : X) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  constructor
  · intro h y hy
    rw [← decode_mem b U, act]
    exact h _ ((decode_mem b U y).mpr hy)
  · rintro h _ ⟨y, hy, rfl⟩
    rw [← act y]
    exact (decode_mem b U _).mpr (h y hy)

end
end Q473.DivisionPullback1923
