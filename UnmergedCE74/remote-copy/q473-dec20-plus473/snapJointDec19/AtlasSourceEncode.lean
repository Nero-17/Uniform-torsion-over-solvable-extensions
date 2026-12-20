import AtlasSourceAffine
import AtlasSourcePull
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4000

theorem sourceEncode {K A : Type} [Field K] [Algebra K ℂ]
    [CommRing A] [Algebra ℂ A] {m : ℕ} (x : Fin m → A)
    (full : Algebra.adjoin ℂ (Set.range x) = ⊤) (h : A) :
    ∃ d : ℕ, ∃ y : Fin d → ℂ, ∃ w : Formula K (Fin (m+d)),
      chartExpression x (tensorFormula y w) = h := by
  have hh : h ∈ Algebra.adjoin ℂ (Set.range x) := by rw [full]; trivial
  induction hh using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    refine ⟨1, fun _ => 0, .var (Fin.castAdd 1 i), ?_⟩
    simp [tensorFormula, Formula.recode, chartExpression, Fin.append_left, Fin.append_right]
  | algebraMap r =>
    refine ⟨1, fun _ => r, .var (Fin.natAdd m (0 : Fin 1)), ?_⟩
    simp [tensorFormula, Formula.recode, chartExpression, Fin.append_left, Fin.append_right]
  | add a b _ _ ha hb =>
    obtain ⟨d,y,w,hw⟩ := ha
    obtain ⟨e,z,v,hv⟩ := hb
    refine ⟨d+e,Fin.append y z,.add (sourceRelabel (m:=m) (Fin.castAdd e) w)
      (sourceRelabel (m:=m) (Fin.natAdd d) v), ?_⟩
    change chartExpression x (tensorFormula (Fin.append y z) (sourceRelabel (m:=m) (Fin.castAdd e) w)) +
      chartExpression x (tensorFormula (Fin.append y z) (sourceRelabel (m:=m) (Fin.natAdd d) v)) = _
    rw [tensorFormula_sourceRelabel, tensorFormula_sourceRelabel,
      show Fin.append y z ∘ Fin.castAdd e = y by funext i; simp [Fin.append_left, Fin.append_right],
      show Fin.append y z ∘ Fin.natAdd d = z by funext i; simp [Fin.append_left, Fin.append_right], hw, hv]
  | mul a b _ _ ha hb =>
    obtain ⟨d,y,w,hw⟩ := ha
    obtain ⟨e,z,v,hv⟩ := hb
    refine ⟨d+e,Fin.append y z,.mul (sourceRelabel (m:=m) (Fin.castAdd e) w)
      (sourceRelabel (m:=m) (Fin.natAdd d) v), ?_⟩
    change chartExpression x (tensorFormula (Fin.append y z) (sourceRelabel (m:=m) (Fin.castAdd e) w)) *
      chartExpression x (tensorFormula (Fin.append y z) (sourceRelabel (m:=m) (Fin.natAdd d) v)) = _
    rw [tensorFormula_sourceRelabel, tensorFormula_sourceRelabel,
      show Fin.append y z ∘ Fin.castAdd e = y by funext i; simp [Fin.append_left, Fin.append_right],
      show Fin.append y z ∘ Fin.natAdd d = z by funext i; simp [Fin.append_left, Fin.append_right], hw, hv]
#print axioms sourceEncode
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

