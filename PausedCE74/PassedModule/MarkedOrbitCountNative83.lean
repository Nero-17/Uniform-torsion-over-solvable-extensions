import MarkedOrbitFieldNative72
namespace Q473Plus.Lie.Grid.Model
open Q473.Main Q473.Variety Q473.PrimeBridge Q473.DepthBridge Q473Plus.Effect.Atlas

variable {K : Type} [Field K] [NumberField K]
local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)

theorem tuple_orbit_index83 {β : Type} (y : β → Ω) (S : Subgroup Γ)
    (detect : ∀ g : Γ, g ∈ S ↔ ∀ i, g (y i) = y i) :
    Nat.card (Set.range (fun g : Γ => fun i => g (y i))) = S.index := by
  let f := fun g : Γ => fun i => g (y i)
  have same (g h : Γ) : f g = f h ↔ (g : Γ ⧸ S) = (h : Γ ⧸ S) := by
    rw [QuotientGroup.eq, detect]
    constructor
    · intro he i
      change g.symm (h (y i)) = y i
      have hi : g (y i) = h (y i) := congrFun he i
      rw [← hi, g.symm_apply_apply]
    · intro he
      funext i
      have hi := he i
      change g.symm (h (y i)) = y i at hi
      exact (congrArg g hi).symm.trans (g.apply_symm_apply (h (y i)))
  let F : Γ ⧸ S → Set.range f :=
    Quotient.lift (fun g : Γ => (⟨f g, g, rfl⟩ : Set.range f)) (by
      intro g h hgh
      exact Subtype.ext ((same g h).mpr (Quotient.sound hgh)))
  have inj : Function.Injective F := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro g h he
    exact (same g h).mp (congrArg Subtype.val he)
  have surj : Function.Surjective F := by
    rintro ⟨_,g,rfl⟩
    exact ⟨(g : Γ ⧸ S), rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective F ⟨inj,surj⟩)).symm

theorem marked_orbit_count83
    (B : AbelianVariety Ω) {H : Type} [Group H] [Finite H]
    [TopologicalSpace H] [DiscreteTopology H]
    [DistribMulAction H (B.sections (CMBasePoint Ω))]
    (comparison : ComplexComparisonAll) (q : Γ →* H) (cont : Continuous q)
    (u : H → GroundMap B B) (realize : ∀ h x, (u h).app (CMBasePoint Ω) x = h • x)
    {R P α β : Type} {n : ℕ}
    {equiv : P → P → Prop} {codes : P → (α → Ω) → Prop}
    {points : P → (β → Ω) → Prop}
    (hc : Separates equiv codes) (hp : Separates equiv points)
    (a : Test R (Fin n)) (c : R → K) (one : R) (hone : c one = 1)
    (w : Fin n → Ω) (hw : a.holds c w) (source : α → Fin n) (target : β → Fin n)
    (sound : ∀ v : Fin n → Ω, a.holds c v →
      ∃ p, codes p (v ∘ source) ∧ points p (v ∘ target))
    (label : (↥(killedBy (B.sections (CMBasePoint Ω)) 3 1) →
      B.sections (CMBasePoint Ω)) → β → Ω)
    (atBase : label (fun x => x.val) = w ∘ target)
    (separate : ∀ h : H, label (fun x => h • x.val) = label (fun x => x.val) →
      ∀ x : killedBy (B.sections (CMBasePoint Ω)) 3 1, h • x.val = x.val)
    (equivariant : ∀ (g : Γ) i, label (fun x => q g • x.val) i = g (w (target i))) :
    let L := IntermediateField.adjoin K (Set.range (w ∘ source))
    let orbit := Set.range (fun g : Γ => fun i => g (w (target i)))
    orbit.Finite ∧ Nat.card orbit = Module.finrank K L ∧
      Nat.card orbit ≤ 3 ^ ((2*B.dim)*(2*B.dim)) := by
  obtain ⟨hd,hb,_,fixes,_⟩ := marked_orbit_field72 B comparison q cont u realize
    hc hp a c one hone w hw source target sound label atBase separate equivariant
  have mark (g : Γ) : (∀ x : killedBy (B.sections (CMBasePoint Ω)) 3 1, q g • x.val = x.val) ↔
      ∀ i, g (w (target i)) = w (target i) := by
    constructor
    · intro h i
      have fixed : (fun x : killedBy (B.sections (CMBasePoint Ω)) 3 1 => q g • x.val) =
          (fun x => x.val) := funext h
      change g (w (target i)) = (w ∘ target) i
      rw [← equivariant, fixed, atBase]
    · intro h
      apply separate (q g)
      funext i
      rw [equivariant, atBase]
      exact h i
  let L := IntermediateField.adjoin K (Set.range (w ∘ source))
  let orbit := Set.range (fun g : Γ => fun i => g (w (target i)))
  have finiteOrbit : orbit.Finite := by
    apply (Set.finite_range (fun h : H => label (fun x => h • x.val))).subset
    rintro _ ⟨g,rfl⟩
    exact ⟨q g, funext (equivariant g)⟩
  letI : FiniteDimensional K L := hd
  have degree : Nat.card orbit = Module.finrank K L := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index]
    exact tuple_orbit_index83 (K := K) (w ∘ target) L.fixingSubgroup
      (fun g => (fixes g).trans (mark g))
  exact ⟨finiteOrbit,degree,degree.le.trans hb⟩

#print axioms marked_orbit_count83
end Q473Plus.Lie.Grid.Model
