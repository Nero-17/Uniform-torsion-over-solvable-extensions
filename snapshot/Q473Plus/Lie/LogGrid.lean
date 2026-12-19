import Q473Plus.Lie.PairDepth
namespace Q473Plus.Lie.Grid.Model
open Matrix NormedSpace
variable {p m : ℕ} [Fact p.Prime] {T : Type} [NormedRing T] [NormedAlgebra ℚ_[p] T]
    (U : Subgroup (Mat m p)ˣ) (X : U → Mat m p)
noncomputable def logGrid : Submodule ℤ_[p] (Mat m p) :=
  scaled (p : ℤ_[p]) (2*m^2+12) (Submodule.span ℤ_[p] (Set.range X))

theorem logGrid_data (ι : Mat m p →+* T)
    (deep : ∀ g, ∃ a, X g = (p : ℤ_[p])^2 • a)
    (expX : ∀ g, exp (ι (X g)) = ι g.val.val)
    (G : Subgroup U) (inside : ∀ g ∈ G, X g ∈ logGrid U X)
    (powers : ∀ g : U, g^(p^(2*m^2+12)) ∈ G)
    (powX : ∀ g : U, X (g^(p^(2*m^2+12))) = (p : ℤ_[p])^(2*m^2+12) • X g)
    (level : ∀ g : U, ∃ a, g.val.val - 1 = (p : ℤ_[p])^2 • a) :
    let L := logGrid U X
    let lg : G → L := fun g => ⟨X g.val,inside _ g.property⟩
    (∀ g ∈ U, ∃ x : L, ∃ Y : Mat m p, L.subtype x = (p : ℤ_[p])^(2*m^2+12) • Y ∧
      (∃ a : Mat m p, Y = (p : ℤ_[p])^2 • a) ∧ exp (ι Y) = ι (g : Mat m p)) ∧
    Submodule.span ℤ_[p] (lg '' (↑(⊤ : Subgroup G) : Set G)) = ⊤ ∧
    (∀ g : G, ∃ Y, L.subtype (lg g) = (p : ℤ_[p])^2 • Y) ∧
    (∀ g : G, exp (ι (L.subtype (lg g))) = ι g.val.val.val) ∧
    (∀ g : G, ∃ Y, g.val.val.val - 1 = (p : ℤ_[p]) • Y) := by
  intro L lg
  refine ⟨?_,?_,fun g => deep g.val,fun g => expX g.val,?_⟩
  · intro g hg
    let u : U := ⟨g,hg⟩
    exact ⟨lg ⟨_,powers u⟩, X u, powX u, deep u, expX u⟩
  · apply top_unique
    intro y _
    obtain ⟨z,hz,hzy⟩ := y.property
    have aux : (p : ℤ_[p])^(2*m^2+12) • z ∈
        (Submodule.span ℤ_[p] (lg '' (↑(⊤ : Subgroup G) : Set G))).map L.subtype := by
      clear hzy
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨g,rfl⟩ := hz
        exact ⟨_,Submodule.subset_span ⟨⟨_,powers g⟩,Subgroup.mem_top _,rfl⟩,powX g⟩
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx
    obtain ⟨w,hw,he⟩ := aux
    have e : w = y := Subtype.ext (he.trans hzy)
    exact e ▸ hw
  · intro g
    obtain ⟨a,ha⟩ := level g.val
    exact ⟨(p : ℤ_[p]) • a,by rw [ha,sq,mul_smul]⟩
end Q473Plus.Lie.Grid.Model
