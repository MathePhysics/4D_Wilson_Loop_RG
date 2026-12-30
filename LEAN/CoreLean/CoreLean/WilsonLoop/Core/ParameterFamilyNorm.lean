module

public import CoreLean.ParamFinalE
public import CoreLean.ParamLocR
public import CoreLean.WilsonLoop.Core.ParameterFamilyFields

/-!
# The norm of the restriction of a form to a part which splits `Y(σ)`

The fields with parameters live on `Z(σ)`, and a set `C` which splits `Y(σ)` contains with a site of
`Z(σ)` its neighbours.  So the restriction to `C` of a form on `Z(σ)` has no jump, and the norm of
the values and of the covariant derivatives does not grow (Core `prop:parameter-field`(iv)).  The
norm reads the configuration on the bonds of `C` only.

## Main statements

* `landauFieldNorm_formP_le`: the norm of the restriction.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom}
  {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {ΩD : Set (Tor (ellT T.L T.mT))}
  {hD : GridDirichlet T hM hR ΩD} {RW m n : ℕ} {Yc σ C : Set (Tor (ellT T.L T.mT))}

/-- **The restriction of a form on `Z(σ)` to a set `C` which splits `Y(σ)` has no larger norm**, also
if the configuration changes off the bonds of `C`. -/
theorem landauFieldNorm_formP_le
    (hsplit : SplitBy (hD := hD) (RW := RW) (YSigma (S := T) m n Yc σ) (T.ef ⁻¹' C))
    {U U' : Config N (SequenceAverages.N0 T)}
    (hU : ∀ x i, T.ef x ∈ C → T.ef (x + unit _ i) ∈ C → U' i x = U i x)
    (A : retainedTripleFineSpace hG (ZSigma hD m n Yc σ)) :
    landauFieldNorm U' (fun _ ↦ 1) (formP C A.val) ≤ landauFieldNorm U (fun _ ↦ 1) A.val := by
  -- a site within distance one of a site of `Z(σ)` lies on the same side of `C`
  have hside {y w : Site (SequenceAverages.N0 T)} (hy : T.ef y ∈ ZSigma hD m n Yc σ)
      (hw : Blocks.dinf w y ≤ 1) : T.ef y ∈ C ↔ T.ef w ∈ C := by
    obtain ⟨q, hq, hY, hyq⟩ := ZSigma_site hy
    have hy9 : y ∈ enl q 9 := enl_mono q (by norm_num) hyq
    have hw9 : w ∈ enl q 9 := enl_mono q (by norm_num) (enl_of_dinf hyq (hw.trans (by norm_num)))
    rcases hsplit q hq 0 (Nat.zero_le _) hY with h | h
    · exact iff_of_true (h hy9) (h hw9)
    · exact iff_of_false (fun hC ↦ h.le_bot ⟨hy9, hC⟩) fun hC ↦ h.le_bot ⟨hw9, hC⟩
  have hsep (x : Site (SequenceAverages.N0 T)) (i : Fin 4) :
      (T.ef x ∈ C ↔ T.ef (x + unit _ i) ∈ C) ∨
        (T.ef x ∉ ZSigma hD m n Yc σ ∧ T.ef (x + unit _ i) ∉ ZSigma hD m n Yc σ) := by
    by_cases hx : T.ef x ∈ ZSigma hD m n Yc σ
    · exact .inl (hside hx (dinf_add_unit x i))
    by_cases hx' : T.ef (x + unit _ i) ∈ ZSigma hD m n Yc σ
    · exact .inl (hside hx' (by rw [Blocks.dinf_comm]; exact dinf_add_unit x i)).symm
    exact .inr ⟨hx, hx'⟩
  have key := landauFieldNorm_glue_le C U U' (fun _ ↦ 1) (fun _ ↦ zero_le_one) hsep hU A 0
  have h0 : formQ C (0 : retainedTripleFineSpace hG (ZSigma hD m n Yc σ)).val = 0 := by
    funext μ x
    simp [formQ]
  rw [h0, add_zero] at key
  refine key.trans (max_le le_rfl ?_)
  rw [show (0 : retainedTripleFineSpace hG (ZSigma hD m n Yc σ)).val = 0 from rfl,
    landauFieldNorm_zero']
  exact landauFieldNorm_nonneg _ _ (fun _ ↦ zero_le_one) _

end CoreLean.WilsonLoop

end
