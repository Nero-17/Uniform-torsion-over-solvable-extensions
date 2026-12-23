import Mathlib

open scoped unitInterval
noncomputable section
namespace Q473Plus.LoopExact2751

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]

def inc (U : Set X) : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩

def cls {x : X} (g : Path x x) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk g)

theorem rep {x : X} (a : FundamentalGroup X x) :
    ∃ g : Path x x, cls g = a := by
  obtain ⟨g, hg⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  exact ⟨g, congrArg (fun q : Path.Homotopic.Quotient x x =>
    FundamentalGroup.fromPath q) hg⟩

theorem cls_eq {x : X} {g h : Path x x} :
    cls g = cls h ↔ g.Homotopic h := by
  constructor
  · intro he
    exact Path.Homotopic.Quotient.exact (congrArg (fun a : FundamentalGroup X x =>
      a.toPath) he)
  · intro he
    exact congrArg (fun q : Path.Homotopic.Quotient x x =>
      FundamentalGroup.fromPath q) (Path.Homotopic.Quotient.eq.mpr he)

theorem in_image (U : Set X) {x : X} (hx : x ∈ U) (g : Path x x)
    (inside : ∀ t, g t ∈ U) :
    cls g ∈ (FundamentalGroup.map (inc U) ⟨x,hx⟩).range := by
  let a : U := ⟨x,hx⟩
  let u : Path a a := {
    toFun := fun t => ⟨g t, inside t⟩
    continuous_toFun := g.continuous.subtype_mk _
    source' := Subtype.ext g.source
    target' := Subtype.ext g.target }
  refine ⟨cls u, ?_⟩
  change cls (u.map (inc U).continuous) = cls g
  exact congrArg cls (by ext t; rfl : u.map (inc U).continuous = g)

/-- Loop avoidance is precisely surjectivity of the actual inclusion map. -/
theorem open_surj_iff (U : Set X) {x : X} (hx : x ∈ U) :
    Function.Surjective (FundamentalGroup.map (inc U) ⟨x,hx⟩) ↔
    ∀ g : Path x x, ∃ h : Path x x, g.Homotopic h ∧ ∀ t, h t ∈ U := by
  constructor
  · intro surj g
    obtain ⟨a,ha⟩ := surj (cls g)
    obtain ⟨h,rfl⟩ := rep a
    exact ⟨h.map (inc U).continuous, cls_eq.mp ha.symm, fun t => (h t).property⟩
  · intro avoid a
    obtain ⟨g,rfl⟩ := rep a
    obtain ⟨h,e,inside⟩ := avoid g
    obtain ⟨u, hu⟩ := in_image U hx h inside
    exact ⟨u, hu.trans (cls_eq.mpr e).symm⟩

/-- The three free edges of a lifted square form a based loop in the fibre. -/
theorem three_edges (p : C(X,B)) {x : X} (g : Path x x)
    (L : C(I × I, X)) (bottom : ∀ t, L (0,t) = g t)
    (left : ∀ t, p (L (t,0)) = p x)
    (top : ∀ t, p (L (1,t)) = p x)
    (right : ∀ t, p (L (t,1)) = p x) :
    ∃ h : Path x x, g.Homotopic h ∧ ∀ t, p (h t) = p x := by
  letI : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace
    ⟨0, le_rfl, zero_le_one⟩
  let a : Path ((0,0) : I × I) (0,1) :=
    ⟨⟨fun t => (0,t), by fun_prop⟩, rfl, rfl⟩
  let b : Path ((0,0) : I × I) (1,0) :=
    ⟨⟨fun t => (t,0), by fun_prop⟩, rfl, rfl⟩
  let c : Path ((1,0) : I × I) (1,1) :=
    ⟨⟨fun t => (1,t), by fun_prop⟩, rfl, rfl⟩
  let d : Path ((0,1) : I × I) (1,1) :=
    ⟨⟨fun t => (t,1), by fun_prop⟩, rfl, rfl⟩
  let u := (b.trans c).trans d.symm
  have h₀ : x = L (0,0) := ((bottom 0).trans g.source).symm
  have h₁ : x = L (0,1) := ((bottom 1).trans g.target).symm
  have e := ((SimplyConnectedSpace.paths_homotopic a u).map L).pathCast h₀ h₁
  have ea : (a.map L.continuous).cast h₀ h₁ = g := by
    ext t
    exact bottom t
  rw [ea] at e
  refine ⟨_, e, ?_⟩
  intro t
  change p (L (u t)) = p x
  have mem : u t ∈ Set.range u := ⟨t,rfl⟩
  rw [show Set.range u = (Set.range b ∪ Set.range c) ∪ Set.range d.symm by
    simp only [u, Path.trans_range]] at mem
  generalize u t = z at mem ⊢
  rcases mem with ((⟨s,rfl⟩ | ⟨s,rfl⟩) | ⟨s,rfl⟩)
  · exact left s
  · exact top s
  · exact right (unitInterval.symm s)

def SquareLift (p : C(X,B)) : Prop :=
  ∀ (H : C(I × I,B)) (g : C(I,X)), (∀ t, p (g t) = H (0,t)) →
    ∃ L : C(I × I,X), (∀ t, L (0,t) = g t) ∧ ∀ z, p (L z) = H z

theorem ker_range (p : C(X,B)) (x : X) (lift : SquareLift p) :
    (FundamentalGroup.map p x).ker =
      (FundamentalGroup.map (inc {z : X | p z = p x}) ⟨x,rfl⟩).range := by
  apply le_antisymm
  · intro a ha
    obtain ⟨g,rfl⟩ := rep a
    change cls (g.map p.continuous) = cls (Path.refl (p x)) at ha
    obtain ⟨H⟩ := cls_eq.mp ha
    obtain ⟨L,hL,proj⟩ := lift H.toHomotopy.toContinuousMap g.toContinuousMap
      (fun t => by change p (g t) = H (0,t); simp)
    obtain ⟨h,e,inside⟩ := three_edges p g L hL
      (fun t => (proj (t,0)).trans (H.source t))
      (fun t => (proj (1,t)).trans (by change H (1,t) = p x; simp))
      (fun t => (proj (t,1)).trans (H.target t))
    rw [cls_eq.mpr e]
    exact in_image {z : X | p z = p x} (x := x) rfl h inside
  · rintro _ ⟨a,rfl⟩
    obtain ⟨g,rfl⟩ := rep a
    let j := inc {z : X | p z = p x}
    change cls ((g.map j.continuous).map p.continuous) = cls (Path.refl (p x))
    apply congrArg cls
    ext t
    exact (g t).property

#print axioms open_surj_iff
#print axioms ker_range
end Q473Plus.LoopExact2751
