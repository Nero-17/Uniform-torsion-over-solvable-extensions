import Q473Plus.Volume.AtlasCost
import Q473Plus.Volume.Frames
import Q473Plus.Volume.MarkedPrimeAtlas
open Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem tower_vol24_extension_frames {ι I O : Type} {m : ℕ} (X : Resolution ι m)
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    {T : O → Type} [∀ o, CommRing (T o)] [∀ o, Algebra ℂ (T o)]
    (left right : O → I) (F : ∀ o, R (left o) →ₐ[ℂ] T o)
    (G : ∀ o, R (right o) →ₐ[ℂ] T o) (l : ∀ o, (T o)ˣ)
    (index : X.J → I) (cover : Function.Surjective index)
    (change : ∀ j, R (index j) →ₐ[ℂ] X.S j)
    (faithful : ∀ j, Function.Injective (change j))
    (hz : ∀ j, (X.C j).z (X.C j).a ≠ 0)
    (sep : ∀ a b, (∀ j, X.logChart j a = X.logChart j b) → a = b)
    (glue : ∀ s : ∀ i, R i, (∀ o, F o (s (left o)) = ↑(l o) * G o (s (right o))) →
      ∃ t : X.M, ∀ j, X.logChart j t = (X.C j).z (X.C j).a ^ m * change j (s (index j)))
    {A : Type} [AddCommGroup A] [Module ℂ A]
    (prime : ∃ e : A →ₗ[ℂ] ↥(frameSections left right F G l), Function.Injective e) :
    ∃ extension : A →ₗ[ℂ] X.regular, Function.Injective extension := by
  obtain ⟨e, hinj⟩ := prime
  choose t ht using fun a : A => glue (e a).val (e a).property
  let f : A →ₗ[ℂ] X.M := {
    toFun := t
    map_add' := by
      intro a b
      apply sep
      intro j
      rw [ht, map_add (X.logChart j), ht, ht, map_add e]
      change _ * change j ((e a).val (index j) + (e b).val (index j)) = _
      rw [map_add, mul_add]
    map_smul' := by
      intro c a
      apply sep
      intro j
      rw [ht, RingHom.id_apply, map_smul (X.logChart j), ht, map_smul e]
      change _ * change j (c • (e a).val (index j)) = _
      rw [map_smul, mul_smul_comm]
  }
  have hr : ∀ a, f a ∈ X.regular := by
    intro a
    unfold Resolution.regular globalVanishing
    simp only [Submodule.mem_iInf]
    intro j
    exact ⟨change j ((e a).val (index j)), ht a j⟩
  refine ⟨f.codRestrict X.regular hr, ?_⟩
  intro a b h
  have he : t a = t b := congrArg Subtype.val h
  apply hinj
  apply Subtype.ext
  funext i
  obtain ⟨j, rfl⟩ := cover i
  apply faithful j
  apply mul_left_cancel₀ (pow_ne_zero m (hz j))
  exact (ht a j).symm.trans ((congrArg (X.logChart j) he).trans (ht b j))

#print axioms tower_vol24_extension_frames
end Q473Plus.Cad
