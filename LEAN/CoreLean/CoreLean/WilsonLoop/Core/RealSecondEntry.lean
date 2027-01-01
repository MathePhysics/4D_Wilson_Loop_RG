module

public import CoreLean.LARestrForms
public import CoreLean.WilsonLoop.Core.RegularFamilies

/-!
# Reality of the second entry under a change of gauge field

## Main statements

* `FormsReal.changeConfig` changes the transports in a divergence representation from one
  gauge field to another. The compensating change of `p` preserves reality on interior bonds.
* `IsLocalShift.IsRegularFamily.real_changeConfig` applies this to the configuration of
  run B at a real parameter of a regular family.

## Implementation notes

The restrictions `restrK` and `restrψ` extend the forms by zero, and `supportedConfigValue`
extends the gauge field by the identity. On an interior bond these extensions leave both
covariant differences unchanged. This lets us apply the reality lemmas for global fields
without imposing any condition on the diagonal of `K` or the boundary values of `p`.

## References

* Supplement `def:regular-families`(iii), `lem:change-of-base`(ii), `lem:regular-real-points`(ii).
* Core `def:local-divergence-form`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace WilsonLoop

open RetainedUnit

variable {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))}
  {U V : Config N (SequenceAverages.N0 S)}
  {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}

omit [NeZero N] in
/-- Restricting a two-form preserves its divergence on interior bonds
(Core `def:local-divergence-form`). Only the two plaquettes in each transverse direction
enter, with the transverse index first. -/
theorem Ds2_restrK_of_isInteriorBond (a : ℂ) (U : Config N (SequenceAverages.N0 S))
    (K : Form2 N (SequenceAverages.N0 S)) (hx : IsInteriorBond S (fineSet S X) μ x) :
    Ds2 a U (restrK S X K) μ x = Ds2 a U K μ x := by
  refine Ds2_congr_stencil (fun _ _ ↦ rfl) fun ν hν ↦ ?_
  obtain ⟨hp, hm⟩ := hx.2 ν hν
  exact ⟨(restrK_agree K ν μ x hν (RetainedSmallField.plaqIn_swap hp)).symm,
    (restrK_agree K ν μ _ hν (RetainedSmallField.plaqIn_swap hm)).symm⟩

omit [NeZero N] in
/-- Restricting a site field preserves its forward difference on every bond of the set
(Core `def:local-divergence-form`). -/
theorem D0_restrψ_of_mem_bondsOf (a : ℂ) (U : Config N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (fineSet S X) μ) :
    D0 a U (restrψ S X ψ) μ x = D0 a U ψ μ x := by
  unfold D0 Dfw
  rw [← restrψ_agree ψ x hx.1, ← restrψ_agree ψ _ hx.2]

/-- Both covariant differences in the second entry are real at an interior bond
(Supplement `lem:regular-real-points`(ii)). The hypotheses concern just the bonds,
plaquettes and sites of the domain of Core `def:local-divergence-form`. -/
theorem Ds2_D0_mem_lie_of_isInteriorBond (hG : G.LieInput)
    (hU : ∀ ν, ∀ y ∈ bondsOf (fineSet S X) ν, U ν y ∈ G.carrier)
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}
    (hK : ∀ ν κ y, ν ≠ κ → PlaqIn (fineSet S X) ν κ y → K ν κ y ∈ G.lie)
    (hψ : ∀ y ∈ fineSet S X, ψ y ∈ G.lie)
    (hx : IsInteriorBond S (fineSet S X) μ x) :
    Ds2 (aC S) U K μ x ∈ G.lie ∧ D0 (aC S) U ψ μ x ∈ G.lie := by
  let W := fineSet S X
  let V := supportedConfigValue S W (restrictSupport S W U)
  have hV : ∀ ν y, V ν y ∈ G.carrier :=
    supportedConfigValue_mem_G (U := restrictSupport S W U) fun b ↦ hU _ _ b.property
  have eV : ∀ ν, ∀ y ∈ bondsOf W ν, V ν y = U ν y :=
    fun _ _ hy ↦ configValue_on S (restrictSupport S W U) hy
  have hKr : ∀ ν κ y, restrK S X K ν κ y ∈ G.lie := by
    intro ν κ y
    unfold restrK
    split_ifs with hp
    · exact hK ν κ y hp.1 hp.2
    · exact G.zero_mem_lie
  have hψr : ∀ y, restrψ S X ψ y ∈ G.lie := by
    intro y
    unfold restrψ
    split_ifs with hy
    · exact hψ y hy
    · exact G.zero_mem_lie
  obtain ⟨eK, eψ⟩ := Ds2_D0_interior S eV hx K ψ
  rw [← eK, ← eψ, ← Ds2_restrK_of_isInteriorBond _ V K hx,
    ← D0_restrψ_of_mem_bondsOf _ V ψ hx.1]
  exact ⟨Ds2_mem_lie hG hV hKr μ x, Dfw_mem_lie hG hV hψr μ x⟩

/-- The correction of `p` in Supplement `lem:change-of-base`(ii) preserves reality
(`lem:regular-real-points`(ii)). This holds for any two gauge fields on the domain,
independently of the size of their difference. The other forms and the base are unchanged. -/
theorem FormsReal.changeConfig {F : BaseForms N S} (hG : G.LieInput)
    (hF : FormsReal G X F)
    (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, U μ x ∈ G.carrier)
    (hV : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, V μ x ∈ G.carrier) :
    FormsReal G X { F with
      p := fun μ x ↦
        F.p μ x + (Ds2 (aC S) U F.K μ x - Ds2 (aC S) V F.K μ x) +
        (D0 (aC S) U F.ψ μ x - D0 (aC S) V F.ψ μ x) } := by
  refine { hF with p := ?_ }
  intro μ x hx
  obtain ⟨hKU, hψU⟩ := Ds2_D0_mem_lie_of_isInteriorBond hG hU hF.K hF.ψ hx
  obtain ⟨hKV, hψV⟩ := Ds2_D0_mem_lie_of_isInteriorBond hG hV hF.K hF.ψ hx
  exact hG.add_mem _ (hG.add_mem _ (hF.p μ x hx) _ (hG.sub_mem hKU hKV)) _
    (hG.sub_mem hψU hψV)

end WilsonLoop

namespace Lattices.SeqDom.IsLocalShift

open WilsonLoop

variable {hG : G.LieInput} {A : SeqDom} {s : A.IsLocalShift}

/-- The reality assertion of Supplement `lem:regular-real-points`(ii). At a real parameter
of `def:regular-families`(iii), read the current of run B with the transports of its own
configuration. The four forms are real on `X⁺` in their respective domains, with no condition
on the auxiliary base of the original family. -/
theorem IsRegularFamily.real_changeConfig {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
    {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)} {j : ℕ}
    {X : Set (Tor (ellT A.L A.mT))} {α₀ α₁ αr : ℝ} {U : Config N (SequenceAverages.N0 s.fine)}
    {F : ℂ → BaseForms N s.fine} (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F)
    {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) :
    FormsReal (S := s.fine) G (plusDomain A X) {
      A := (F t).A
      K := (F t).K
      ψ := (F t).ψ
      p := fun μ x ↦
        (F t).p μ x +
          (Ds2 (aC s.fine) U (F t).K μ x - Ds2 (aC s.fine) ((F t).cfg U) (F t).K μ x) +
          (D0 (aC s.fine) U (F t).ψ μ x - D0 (aC s.fine) ((F t).cfg U) (F t).ψ μ x) } := by
  have hr := h.real t ht
  refine hr.changeConfig hG h.real_mem (V := (F t).cfg U) ?_
  intro μ x hx
  exact expMul_apply_mem_carrier (a0 s.fine) (hr.A μ x hx) (h.real_mem μ x hx)

end Lattices.SeqDom.IsLocalShift

end CoreLean
