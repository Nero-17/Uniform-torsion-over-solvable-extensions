import Mathlib
open CategoryTheory
namespace Q473.CE74.Pointed2775
noncomputable section
variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

theorem same_endpoint (x : X) (g h : G) :
    (QuotientGroup.mk g : G ⧸ MulAction.stabilizer G x) = QuotientGroup.mk h ↔
    g • x = h • x := by
  rw [QuotientGroup.eq, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
  exact eq_comm

def endpoint (x : X) (onto : ∀ y : X, ∃ g : G, g • x = y) :
    (G ⧸ MulAction.stabilizer G x) ≃ X := by
  let e : (G ⧸ MulAction.stabilizer G x) → X :=
    Quotient.lift (fun g : G => g • x) (by
      intro g h rel
      exact (same_endpoint x g h).mp (Quotient.sound rel))
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn with
    | _ g =>
      induction b using Quotient.inductionOn with
      | _ h => exact (same_endpoint x g h).mpr
  · intro y
    obtain ⟨g, hg⟩ := onto y
    exact ⟨QuotientGroup.mk g, hg⟩

theorem reduction (x : X) (y : Y)
    (tx : ∀ z : X, ∃ g : G, g • x = z)
    (ty : ∀ z : Y, ∃ g : G, g • y = z)
    (p : X → Y) (hp : p x = y) (act : ∀ (g : G) z, p (g • z) = g • p z) :
    MulAction.stabilizer G x ≤ MulAction.stabilizer G y ∧
    ∀ g : G, (endpoint y ty).symm (p (endpoint x tx (QuotientGroup.mk g))) =
      QuotientGroup.mk g := by
  constructor
  · intro g hg
    change g • x = x at hg
    change g • y = y
    rw [← hp, ← act, hg]
  · intro g
    apply (endpoint y ty).injective
    rw [Equiv.apply_symm_apply]
    change p (g • x) = g • y
    rw [act, hp]

/-- A pointed equivariant comparison is forced by its value at the basepoint. -/
theorem pointed_unique (x : X) (tx : ∀ z : X, ∃ g : G, g • x = z)
    (f h : X → Y) (atPoint : f x = h x)
    (ef : ∀ (g : G) z, f (g • z) = g • f z)
    (eh : ∀ (g : G) z, h (g • z) = g • h z) : f = h := by
  funext z
  obtain ⟨g,rfl⟩ := tx z
  rw [ef, eh, atPoint]

/-- Apply to the Riemann existence functor and the actual pullback tower B. -/
theorem lift_tower {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (A B : ℕ → C)
    (a : ∀ n, A (n+1) ⟶ A n) (b : ∀ n, B (n+1) ⟶ B n)
    (e : ∀ n, F.obj (A n) ≅ F.obj (B n))
    (compat : ∀ n, F.map (a n) ≫ (e n).hom = (e (n+1)).hom ≫ F.map (b n)) :
    ∃ t : ∀ n, A n ≅ B n, (∀ n, F.map (t n).hom = (e n).hom) ∧
      ∀ n, a n ≫ (t n).hom = (t (n+1)).hom ≫ b n := by
  let t : ∀ n, A n ≅ B n := fun n =>
    { hom := F.preimage (e n).hom
      inv := F.preimage (e n).inv
      hom_inv_id := by apply F.map_injective; simp
      inv_hom_id := by apply F.map_injective; simp }
  have ht : ∀ n, F.map (t n).hom = (e n).hom := by intro n; simp [t]
  refine ⟨t, ht, ?_⟩
  intro n
  apply F.map_injective
  rw [Functor.map_comp, Functor.map_comp, ht, ht]
  exact compat n
end
end Q473.CE74.Pointed2775
