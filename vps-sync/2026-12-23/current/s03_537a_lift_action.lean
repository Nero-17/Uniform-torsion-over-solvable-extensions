import s03_537a_conditional
import s03_537a_basis

namespace Q473Plus.Paper537
variable {p n : ℕ} [Fact p.Prime]
variable {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]

private theorem matrix_of_lift
    (B : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] V) (inj : Function.Injective B)
    (A : V →ₗ[ℤ_[p]] V) (h : ∀ x, ∃ y, B y = A (B x)) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ_[p], ∀ x, B (M.mulVec x) = A (B x) := by
  choose f hf using h
  let F : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] (Fin n → ℤ_[p]) :=
    { toFun := f
      map_add' := by
        intro x y
        apply inj
        rw [hf, map_add, map_add, map_add, hf, hf]
      map_smul' := by
        intro r x
        apply inj
        rw [RingHom.id_apply, hf, map_smul, map_smul, map_smul, hf] }
  refine ⟨LinearMap.toMatrix' F, fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact hf x

theorem lift_action
    (B : (Fin n → ℤ_[p]) →ₗ[ℤ_[p]] V) (inj : Function.Injective B)
    (sandwich : ∀ v : V, ∃ w, B w = (p : ℤ_[p]) • v)
    (Y g : V →ₗ[ℤ_[p]] V)
    (deep : ∀ v, ∃ w : V, Y v = (p : ℤ_[p])^3 • w)
    (near : ∀ v, ∃ w : V, g v - v = (p : ℤ_[p]) • w) :
    (∃ Z : Matrix (Fin n) (Fin n) ℤ_[p],
      (∀ x, B (Z.mulVec x) = Y (B x)) ∧ ∃ W, Z = (p : ℤ_[p])^2 • W) ∧
    (∃ M : Matrix (Fin n) (Fin n) ℤ_[p], ∀ x, B (M.mulVec x) = g (B x)) ∧
    ∀ v ∈ LinearMap.range B, g v ∈ LinearMap.range B := by
  have hy (x) : ∃ y, B y = Y (B x) := by
    obtain ⟨v, hv⟩ := deep (B x)
    obtain ⟨w, hw⟩ := sandwich v
    exact ⟨(p : ℤ_[p])^2 • w, by rw [map_smul, hw, ← mul_smul, hv, ← pow_succ]⟩
  have hg (x) : ∃ y, B y = g (B x) := by
    obtain ⟨v, hv⟩ := near (B x)
    obtain ⟨w, hw⟩ := sandwich v
    exact ⟨w + x, by rw [map_add, hw, ← hv, sub_add_cancel]⟩
  obtain ⟨Z, hZ⟩ := matrix_of_lift B inj Y hy
  obtain ⟨M, hM⟩ := matrix_of_lift B inj g hg
  refine ⟨⟨Z, hZ, lattice_depth B inj sandwich Y deep Z hZ⟩, ⟨M, hM⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨M.mulVec x, hM x⟩

theorem two_blocks_lift_action (hn : 3 ≤ n)
    (Y g : Module.End ℤ_[p] (Fin (n+n) → ℤ_[p]))
    (deep : ∀ v, ∃ w, Y v = (p : ℤ_[p])^3 • w)
    (near : ∀ v, ∃ w, g v - v = (p : ℤ_[p]) • w) :
    let a : Fin (n+n) := ⟨n-1, by omega⟩
    let b : Fin (n+n) := ⟨(n+1)/2-1, by omega⟩
    let c : Fin (n+n) := ⟨n, by omega⟩
    let L := Submodule.span ℤ_[p] {Basis.unitVec a + Basis.unitVec c, Basis.unitVec b} ⊔
      LinearMap.range ((p : ℤ_[p]) • (LinearMap.id :
        (Fin (n+n) → ℤ_[p]) →ₗ[ℤ_[p]] (Fin (n+n) → ℤ_[p])))
    ∃ B : Module.End ℤ_[p] (Fin (n+n) → ℤ_[p]),
      Function.Injective B ∧ LinearMap.range B = L ∧
      (∃ Z : Matrix (Fin (n+n)) (Fin (n+n)) ℤ_[p],
        (∀ x, B (Z.mulVec x) = Y (B x)) ∧ ∃ W, Z = (p : ℤ_[p])^2 • W) ∧
      (∃ M : Matrix (Fin (n+n)) (Fin (n+n)) ℤ_[p], ∀ x, B (M.mulVec x) = g (B x)) ∧
      ∀ v ∈ L, g v ∈ L := by
  dsimp only
  obtain ⟨B, hinj, hs, hL⟩ := Basis.two_blocks (p := p) hn
  refine ⟨B, hinj, hL, ?_⟩
  rw [← hL]
  exact lift_action B hinj hs Y g deep near

end Q473Plus.Paper537
