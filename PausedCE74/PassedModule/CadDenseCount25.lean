import CadRealCount25

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem denseActionsFinite25 (s : Set G) (hs : s.Finite)
    (hd : Dense (Subgroup.closure s : Set G)) (n : ℕ) :
    {ρ : G →* Equiv.Perm (Fin n) | ∀ i j, IsOpen {g : G | ρ g i = j}}.Finite := by
  classical
  letI := hs.fintype
  let A := {ρ : G →* Equiv.Perm (Fin n) | ∀ i j, IsOpen {g : G | ρ g i = j}}
  let code : A → (s → Equiv.Perm (Fin n)) := fun ρ g => ρ.val g.val
  have injective : Function.Injective code := by
    intro ρ τ h
    let E : Subgroup G :=
      { carrier := {g | ρ.val g = τ.val g}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          change ρ.val a = τ.val a at ha
          change ρ.val b = τ.val b at hb
          change ρ.val (a * b) = τ.val (a * b)
          rw [map_mul, map_mul, ha, hb]
        inv_mem' := by
          intro a ha
          change ρ.val a = τ.val a at ha
          change ρ.val a⁻¹ = τ.val a⁻¹
          rw [map_inv, map_inv, ha] }
    have incl : Subgroup.closure s ≤ E := by
      rw [Subgroup.closure_le]
      intro g hg
      change ρ.val g = τ.val g
      exact congrFun h (⟨g, hg⟩ : s)
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    apply Equiv.ext
    intro i
    have op := (ρ.property i (ρ.val g i)).inter (τ.property i (τ.val g i))
    obtain ⟨x, hx, hxE⟩ := (mem_closure_iff.mp (hd g)) _ op ⟨rfl, rfl⟩
    have he : ρ.val x = τ.val x := incl hxE
    exact hx.1.symm.trans ((congrArg (fun p : Equiv.Perm (Fin n) => p i) he).trans hx.2)
  letI : Finite A := Finite.of_injective code injective
  exact Set.finite_def.mpr ⟨Fintype.ofFinite A⟩

theorem denseActualImages25 [CompactSpace G] (s : Set G) (hs : s.Finite)
    (hd : Dense (Subgroup.closure s : Set G)) {X : Type*} (image : X → Subgroup G)
    (Y : Set X) (b : ℕ)
    (bound : ∀ x ∈ Y, IsOpen (image x : Set G) ∧ Nat.card (G ⧸ image x) ≤ b) :
    (image '' Y).Finite := by
  apply (realBoundedRepresentatives25 (G := G) b
    (fun n _ => denseActionsFinite25 s hs hd n)).subset
  rintro _ ⟨x,hx,rfl⟩
  exact bound x hx

end Q473Plus.Cad
