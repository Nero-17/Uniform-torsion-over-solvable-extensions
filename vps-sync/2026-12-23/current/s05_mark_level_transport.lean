import s05_mark_divN
import s05_mark_divN_natural
import s05_mark_lattice_action
import s05_mark_num_comp
import s05_mark_pair_a

noncomputable section
namespace Q473.MarkTransport
open Mark.NumComp
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  (Λ : AddSubgroup V) (p N : ℕ) (T : V ≃ₗ[ℚ] V)

instance levelModule : Module (ZMod N) (level Λ N) :=
  AddCommGroup.zmodModule (fun x : level Λ N => show N • x = 0 from
    Subtype.ext (show N • x.val = 0 from x.property))

def D (hn : 0 < N) : MarkLattice.M N Λ ≃ₗ[ZMod N] level Λ N :=
  let d : MarkLattice.M N Λ ≃+ level Λ N := MarkDivN.levelEquiv Λ N hn
  { d with
    map_smul' := by
      intro r x
      change d (r • x) = r • d x
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective r
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul] }

def restrictNum (h : ∀ v ∈ Λ, p • T v ∈ Λ) : Λ →+ Λ where
  toFun x := ⟨p • T x, h _ x.property⟩
  map_zero' := Subtype.ext (map_zero (numerator p T))
  map_add' x y := Subtype.ext (map_add (numerator p T) x.val y.val)

def F (h : ∀ v ∈ Λ, p • T v ∈ Λ) : level Λ N →ₗ[ZMod N] level Λ N :=
  AddMonoidHom.toZModLinearMap N (action Λ p N T h)

theorem D_mk (hn : 0 < N) (x : Λ) :
    (D Λ N hn (QuotientAddGroup.mk x)).val =
      QuotientAddGroup.mk ((N : ℚ)⁻¹ • x.val) :=
  MarkDivN.levelEquiv_mk Λ N hn x

theorem intertwine (hn : 0 < N) (h : ∀ v ∈ Λ, p • T v ∈ Λ)
    (m : MarkLattice.M N Λ) :
    D Λ N hn (MarkLattice.induced N (restrictNum Λ p T h) m) =
      F Λ p N T h (D Λ N hn m) := by
  refine QuotientAddGroup.induction_on m fun x => ?_
  rw [MarkLattice.induced_mk]
  apply Subtype.ext
  change (D Λ N hn (QuotientAddGroup.mk (restrictNum Λ p T h x))).val =
    descend Λ p T h (D Λ N hn (QuotientAddGroup.mk x)).val
  rw [D_mk, D_mk]
  exact (Mark.DivNNatural.divN_natural Λ (p • T.toLinearMap) h N x.val).symm

theorem transport (hp : p.Coprime N) (hn : 0 < N)
    (h : ∀ v ∈ Λ, p • T v ∈ Λ) (g : ∀ v ∈ Λ, p • T.symm v ∈ Λ) :
    let A := F Λ p N T h
    let B := F Λ p N T.symm g
    ∃ (u : ZMod N) (S : level Λ N ≃ₗ[ZMod N] level Λ N),
      u * (p : ZMod N) = 1 ∧
      (∀ x, A x = (p : ZMod N) • S x) ∧
      (∀ x, S x = u • A x) ∧ (∀ x, S.symm x = u • B x) ∧
      (∀ s : Module.End (ZMod N) (level Λ N),
        (∀ x, A (s x) = s (A x)) → (∀ x, B (s x) = s (B x)) →
        (∀ x, S (s x) = s (S x)) ∧ (∀ x, S.symm (s x) = s (S.symm x))) ∧
      (∀ x : Λ, D Λ N hn (u • QuotientAddGroup.mk (restrictNum Λ p T h x)) =
        S (D Λ N hn (QuotientAddGroup.mk x))) ∧
      (∀ x : Λ, D Λ N hn (u • QuotientAddGroup.mk (restrictNum Λ p T.symm g x)) =
        S.symm (D Λ N hn (QuotientAddGroup.mk x))) := by
  intro A B
  let C := {s : Module.End (ZMod N) (level Λ N) //
    (∀ x, A (s x) = s (A x)) ∧ (∀ x, B (s x) = s (B x))}
  obtain ⟨u,S,hu,hs,hi,cs,ci,ds,di⟩ := CE74.MarkPairA.levelActions hp
    (D Λ N hn) (MarkLattice.induced N (restrictNum Λ p T h))
    (MarkLattice.induced N (restrictNum Λ p T.symm g)) A B
    (fun s : C => s.val) (fun s => s.property.1) (fun s => s.property.2)
    (intertwine Λ p N T hn h) (intertwine Λ p N T.symm hn g)
    (fun x => by rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]; exact ab Λ p N T h g x)
    (fun x => by rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]; exact ba Λ p N T h g x)
  refine ⟨u,S,hu,?_,hs,hi,?_,fun x => ds (QuotientAddGroup.mk x),
    fun x => di (QuotientAddGroup.mk x)⟩
  · intro x
    rw [hs, ← mul_smul, mul_comm _ u, hu, one_smul]
  · intro s sa sb
    exact ⟨cs ⟨s,sa,sb⟩, ci ⟨s,sa,sb⟩⟩

#print axioms transport
end Q473.MarkTransport
