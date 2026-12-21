import Q473StrataRenameSatNative111
import Q473StrataCodeListsNative110
import SearchLift19Wide
namespace Q473Plus.Effect.FiniteProof
open Extend19 Lift19

theorem renameOccNative111 {B X C Y K : Type} [Field K]
    [DecidableEq B] [DecidableEq X] [DecidableEq C] [DecidableEq Y]
    (c : ℕ → K) (hc : Function.Surjective c)
    (p q : List (EquationCode (B ⊕ X))) (base : C ≃ B) (point : Y ≃ X) :
    ∃ p' q' : List (EquationCode (C ⊕ Y)), tableOcc c p' q' = tableOcc c p q := by
  let r := Equiv.sumCongr base.symm point.symm
  obtain ⟨p',q',he,hn⟩ := codeTwoListsNative110 c hc
    ((p.map (decodeEquation c)).map (fun g => MvPolynomial.rename r g))
    ((q.map (decodeEquation c)).map (fun g => MvPolynomial.rename r g))
  refine ⟨p',q',?_⟩
  funext m
  apply propext
  constructor
  · rintro ⟨u,s,hm,hs⟩
    refine ⟨u ∘ base.symm,s.map (lift19Point point.symm),by rw [Finset.card_map,hm],?_⟩
    intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
    have h := hs x hx
    rw [he,hn] at h
    exact (renameSatNative111 _ _ base point u x).mp h
  · rintro ⟨u,s,hm,hs⟩
    refine ⟨u ∘ base,s.map (lift19Point point),by rw [Finset.card_map,hm],?_⟩
    intro v hv
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hv
    rw [he,hn]
    apply (renameSatNative111 _ _ base point (u ∘ base) (x ∘ point)).mpr
    have hu : (u ∘ base) ∘ base.symm = u := by funext i; simp
    have hx' : (x ∘ point) ∘ point.symm = x := by funext i; simp
    rw [hu,hx']
    exact hs x hx
end Q473Plus.Effect.FiniteProof
