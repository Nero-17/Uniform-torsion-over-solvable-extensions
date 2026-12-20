import FiniteDerived53
import FiniteFixed53

namespace Q473Plus.Cad

open scoped commutatorElement

variable {G M : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup M] [DistribMulAction G M]

theorem closedDerived53_antitone (H : Subgroup G) (h : IsClosed (H : Set G)) :
    Antitone (D H) := by
  apply antitone_nat_of_succ_le
  intro n
  have hc : IsClosed (D H n : Set G) := by
    cases n with
    | zero => exact h
    | succ n => exact isClosed_closure
  have hle : ⁅D H n, D H n⁆ ≤ D H n := by
    apply Subgroup.commutator_le.mpr
    intro a ha b hb
    exact (D H n).mul_mem ((D H n).mul_mem ((D H n).mul_mem ha hb)
      ((D H n).inv_mem ha)) ((D H n).inv_mem hb)
  exact closure_minimal (show ((⁅D H n, D H n⁆ : Subgroup G) : Set G) ⊆
    (D H n : Set G) from hle) hc

theorem finiteRigidity53 (H : Subgroup G) (h : IsClosed (H : Set G))
    (e : G ≃* G) (he : Continuous e) (hi : Continuous e.symm)
    (u : M ≃+ M) (hu : ∀ g x, u (g • x) = e g • u x) :
    ∃ (a : Antitone (D H)) (b : Antitone (D (H.map e.toMonoidHom)))
      (f : ∀ n, ↥(fixed53 (M := M) (D H n)) ≃+
        ↥(fixed53 (M := M) (D (H.map e.toMonoidHom) n))),
      (∀ n x, (f n x).val = u x.val) ∧
      ∀ i j (ij : i ≤ j) x, f j (fixed53Inclusion _ a ij x) =
        fixed53Inclusion _ b ij (f i x) := by
  let E : G ≃ₜ G := ⟨e.toEquiv, he, hi⟩
  have h' : IsClosed (H.map e.toMonoidHom : Set G) := E.isClosedMap _ h
  have a := closedDerived53_antitone H h
  have b := closedDerived53_antitone _ h'
  refine ⟨a, b, fixed53Equiv _ _ e u (map_D H e he hi) hu, fun _ _ => rfl, ?_⟩
  intro i j ij x
  exact fixed53_natural _ _ e u (map_D H e he hi) hu a b ij x

end Q473Plus.Cad
