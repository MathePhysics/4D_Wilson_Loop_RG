module

public import CoreLean.WilsonLoop.Core.AffinePairRepresentative
public import CoreLean.WilsonLoop.Core.TwoRunStep
public import CoreLean.WilsonLoop.Proof.RegularFamilyCurrent
import CoreLean.LACritPair
import CoreLean.WilsonLoop.Core.SourceMapLocality

/-!
# Schwarz comparison for the quadruples of a regular family

## Main definitions

* `BaseForms.quadAtCfg` reads the three forms at the configuration of the pair.
* `Quad.onSites` takes the quadruple of the restricted pair with the boundary convention of
  Core `lem:space-admissible`.

## Main statements

* `IsRealPointDefect.quadMap_eqOn_gauge` identifies the quadruple of run A with the gauge
  transform at one. The corresponding identity of pairs gives
  `IsRegularFamily.norm_sub_le_of_quadMap_pair`.
* `BaseForms.norm_sub_le_of_pairQuad_comb` compares the local quadruples of case (b) on any
  finite set of sites.
* `exists_quadruple_comparison_of_isRegularFamily` chooses the correction before the function
  and bounds the change between zero and one, without gauge invariance of the function.

## Implementation notes

The diagonal of the two-form is set to zero. This commutes with averaging and leaves the
current unchanged. The Supplement uses the formula for the third form on the extended data.
For a function on the local quadruples of the Core, compose with `Quad.onSites`.
Only the composite along the open disc has to be holomorphic and bounded. Writing the disc
by its inverse radius also covers a zero inverse radius.

## References

Supplement `def:two-run-step`(ii), `eq:pull-back`, `lem:change-of-base`(iii),
`eq:regular-conditions`, `lem:regular-real-points`(iii)–(iv).
Core `lem:activity-term`(b), `lem:space-admissible`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages WalkFamilies WilsonLoop RetainedSmallField RetainedVariational

variable {N : ℕ} {S : SeqDom} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The quadruple of the restriction to `Y` of the pair of `q` (Core `lem:space-admissible`).
Its third form is zero off the interior bonds. -/
def WalkFamilies.Quad.onSites (q : Quad S N) (Y : Finset (Site (SequenceAverages.N0 S))) :
    Quad S N :=
  pairQuad rfl (WilsonLoop.PairOn.ofConfig Y q.U q.J) ⟨q.K, q.ψ, q.p⟩

/-- Removing the diagonal of `K` leaves the current in Core `eq:divergence-form` unchanged. -/
@[simp] theorem WilsonLoop.SecondEntryForms.secondEntry_offDiag {n : ℕ} [NeZero n]
    (F : SecondEntryForms N n) (a : ℂ) (V : Config N n) :
    F.offDiag.secondEntry a V = F.secondEntry a V := by
  simp [SecondEntryForms.secondEntry]

namespace WilsonLoop.BaseForms

variable (P : BaseForms N S) (U : Config N (SequenceAverages.N0 S))

/-- The quadruple `(U', K, ψ, p'')` of Supplement `lem:regular-real-points`, with `p''` formed
on the whole lattice and the unread diagonal of `K` set to zero. -/
def quadAtCfg : Quad S N :=
  Quad.ofForms (P.cfg U) (P.atCfg U).toSecondEntryForms.offDiag

@[simp] theorem quadAtCfg_U : (P.quadAtCfg U).U = P.cfg U := rfl

@[simp] theorem quadAtCfg_K : (P.quadAtCfg U).K = P.toSecondEntryForms.offDiag.K := rfl

@[simp] theorem quadAtCfg_ψ : (P.quadAtCfg U).ψ = P.ψ := rfl

@[simp] theorem quadAtCfg_p : (P.quadAtCfg U).p = (P.atCfg U).p := rfl

/-- Reading the forms at the configuration preserves the current
(Supplement `lem:regular-real-points`). -/
@[simp] theorem quadAtCfg_J : (P.quadAtCfg U).J = P.second U := by
  rw [quadAtCfg, Quad.ofForms_J, SecondEntryForms.secondEntry_offDiag]
  exact P.second_atCfg U

/-- The local quadruple of case (b) of Core `lem:activity-term` for the pair of `P` on `Y`. -/
theorem quadAtCfg_onSites (Y : Finset (Site (SequenceAverages.N0 S))) :
    (P.quadAtCfg U).onSites Y =
      pairQuad rfl (WilsonLoop.PairOn.ofConfig Y (P.cfg U) (P.second U))
        P.toSecondEntryForms.offDiag := by
  rw [Quad.onSites, quadAtCfg_U, quadAtCfg_J]
  rfl

/-- The forms at zero along the line of Supplement `lem:regular-real-points`(iii). -/
@[simp] theorem comb_zero (D : BaseForms N S) : P.comb 0 D = P := by
  simp [comb]

/-- **Schwarz comparison for functions of quadruples** (Supplement
`lem:regular-real-points`(iv)). This holds along any line of forms, for any complex normed
target. Only the bound on the open disc is needed. -/
theorem norm_sub_le_of_quadAtCfg_comb (D : BaseForms N S) {j : ℕ} {C α₁ β M : ℝ}
    (hC₀ : 0 ≤ C * α₁) (hC : C * α₁ ≤ 1 / 2) (hβ : 0 ≤ β) {f : Quad S N → E}
    (hf : DifferentiableOn ℂ (fun w ↦ f ((P.comb w D).quadAtCfg U))
      {w | C * α₁ * (a0 S / sp S.L S.k j) ^ β * ‖w‖ < 1})
    (hM : ∀ w : ℂ, C * α₁ * (a0 S / sp S.L S.k j) ^ β * ‖w‖ < 1 →
      ‖f ((P.comb w D).quadAtCfg U)‖ ≤ M) :
    ‖f ((P.comb 1 D).quadAtCfg U) - f (P.quadAtCfg U)‖ ≤
      2 * C * α₁ * (a0 S / sp S.L S.k j) ^ β * M := by
  simpa only [comb_zero] using norm_sub_le_of_differentiableOn_regularDisc hC₀ hC
    (a0_pos S) (WalkFamilies.a0_le_sp j) hβ hf hM

/-- Supplement `lem:regular-real-points`(iv) for the quadruples of case (b) of Core
`lem:activity-term` on a set of sites `Y`, with the third form set to zero off the interior
bonds as in Core `lem:space-admissible`. -/
theorem norm_sub_le_of_pairQuad_comb (D : BaseForms N S) (Y : Finset (Site (SequenceAverages.N0 S)))
    {j : ℕ} {C α₁ β M : ℝ} (hC₀ : 0 ≤ C * α₁) (hC : C * α₁ ≤ 1 / 2) (hβ : 0 ≤ β)
    {f : Quad S N → E}
    (hf : DifferentiableOn ℂ (fun w ↦ f (pairQuad rfl
      (WilsonLoop.PairOn.ofConfig Y ((P.comb w D).cfg U) ((P.comb w D).second U))
      (P.comb w D).toSecondEntryForms.offDiag))
      {w | C * α₁ * (a0 S / sp S.L S.k j) ^ β * ‖w‖ < 1})
    (hM : ∀ w : ℂ, C * α₁ * (a0 S / sp S.L S.k j) ^ β * ‖w‖ < 1 →
      ‖f (pairQuad rfl (WilsonLoop.PairOn.ofConfig Y ((P.comb w D).cfg U) ((P.comb w D).second U))
        (P.comb w D).toSecondEntryForms.offDiag)‖ ≤ M) :
    ‖f (pairQuad rfl (WilsonLoop.PairOn.ofConfig Y ((P.comb 1 D).cfg U) ((P.comb 1 D).second U))
        (P.comb 1 D).toSecondEntryForms.offDiag) -
      f (pairQuad rfl (WilsonLoop.PairOn.ofConfig Y (P.cfg U) (P.second U))
        P.toSecondEntryForms.offDiag)‖ ≤ 2 * C * α₁ * (a0 S / sp S.L S.k j) ^ β * M := by
  simp_rw [← quadAtCfg_onSites] at hf hM ⊢
  exact P.norm_sub_le_of_quadAtCfg_comb U D hC₀ hC hβ (f := fun q ↦ f (q.onSites Y)) hf hM

end WilsonLoop.BaseForms

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} {s : A.IsLocalShift} {U : Config N (SequenceAverages.N0 s.fine)}
  {P : BaseForms N s.fine} {D : BaseForms N A}

/-- In Supplement `def:two-run-step`(ii), the image of the quadruple of a pair uses the
averages at `U'` of the forms read there, including the torus lift at `U'` on `p''`. -/
theorem quadMap_quadAtCfg (s : A.IsLocalShift) (U : Config N (SequenceAverages.N0 s.fine))
    (P : BaseForms N s.fine) :
    s.quadMap (P.quadAtCfg U) = Quad.ofForms (s.twoRunAverage (P.cfg U))
      (s.pullForms (P.cfg U) (s.torusLiftT (P.cfg U)) (P.atCfg U)).toSecondEntryForms.offDiag := by
  let Q := P.atCfg U
  let R : BaseForms N s.fine := { Q with K := Q.toSecondEntryForms.offDiag.K }
  have havg : (s.pullForms (P.cfg U) (s.torusLiftT (P.cfg U)) R).toSecondEntryForms =
      (s.pullForms (P.cfg U) (s.torusLiftT (P.cfg U)) Q).toSecondEntryForms.offDiag := by
    rw [toSecondEntryForms_pullForms_torusLiftT, toSecondEntryForms_pullForms_torusLiftT]
    exact ChangeOfBase.averageForms_offDiag (h := hS A) (m := A.mT) (k := A.k)
      (P.cfg U) Q.toSecondEntryForms
  rw [← havg]
  have hp := MultiscaleAverages.firstFormLiftT_eq (h := hS A) (m := A.mT) (k := A.k)
    (P.cfg U) R.p
  simp only [quadMap, sourceMap, Quad.ofForms, BaseForms.quadAtCfg, SecondEntryForms.offDiag_p]
  congr 1

variable [NeZero (hS A)] [NeZero A.mT] {G : GaugeGroup N} {hG : G.LieInput}
  {X : Set (Tor (ellT A.L A.mT))} {j : ℕ} {β γ δ : ℝ}

/-- **The quadruple at one** in Supplement `lem:regular-real-points`(iii). The defect identities
of `lem:change-of-base`(iii) give equality after the site gauge on the cells of `X`. -/
theorem IsRealPointDefect.quadMap_eqOn_gauge (h : s.IsRealPointDefect hG β X j γ δ U P D) :
    (s.quadMap (P.quadAtCfg U)).EqOn
      ((((s.pullForms U (s.torusLiftT U) P).comb 1 D).quadAtCfg (s.twoRunAverage U)).gauge
        (s.twoRunSiteFactor U P.A)) (fineSet A X) := by
  rw [quadMap_quadAtCfg]
  refine ⟨fun y hy ↦ ?_, fun μ y hy _ ↦ ⟨?_, h.p_eq y hy μ⟩, fun μ ν y hy _ _ _ ↦ ?_⟩
  · simpa [Quad.gauge, Quad.ofForms, BaseForms.comb, BaseForms.toSecondEntryForms] using!
      h.ψ_eq y hy
  · rw [Quad.gauge, BaseForms.quadAtCfg_U, BaseForms.cfg_comb_of_A_eq_zero h.A_eq_zero]
    exact h.average_eq y hy μ
  · obtain rfl | hμν := eq_or_ne μ ν
    · simp [Quad.gauge, Quad.ofForms, Ad]
    · simpa [Quad.gauge, Quad.ofForms, BaseForms.comb, BaseForms.toSecondEntryForms,
        SecondEntryForms.offDiag_K_of_ne _ hμν] using! h.K_eq y hy μ ν hμν

/-- **The pair at one** in Supplement `lem:regular-real-points`(iii). The equality of currents
on all bonds of `X` uses the current identity of the defect, including at the boundary. -/
theorem IsRealPointDefect.restrictPair_quadMap_eq_gaugePair
    (h : s.IsRealPointDefect hG β X j γ δ U P D) :
    restrictPair A X (s.quadMap (P.quadAtCfg U)).U (s.quadMap (P.quadAtCfg U)).J =
      gaugePair A (s.twoRunSiteFactor U P.A)
        (((s.pullForms U (s.torusLiftT U) P).comb 1 D).pairOn X (s.twoRunAverage U)) := by
  rw [quadMap_quadAtCfg, Quad.ofForms_U, Quad.ofForms_J, SecondEntryForms.secondEntry_offDiag,
    BaseForms.pairOn, BaseForms.cfg_comb_of_A_eq_zero h.A_eq_zero]
  -- The restriction lemma is stated for positive matrix size.
  rcases eq_zero_or_neZero N with rfl | _
  · exact Subsingleton.elim _ _
  refine restrictPair_gauge_eq (fun μ y hy ↦ h.average_eq y hy.1 μ) (fun μ y hy ↦ ?_)
  rw [BaseForms.second_comb, one_smul]
  exact h.second_eq y hy.1 μ

variable [NeZero N] {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
  {F : ℂ → BaseForms N s.fine} {α₀ α₁ αr C M t : ℝ}

/-- The pair estimate of Supplement `lem:regular-real-points`(iv) at the pair of the
corresponding quadruple of run A. The correction is assumed here (expected from
`lem:regular-real-points`(iii)), as is the inclusion in the complexification (expected from
Core `lem:logarithm`(ii) for a compact connected group). -/
theorem IsRegularFamily.norm_sub_le_of_quadMap_pair
    (h : s.IsRegularFamily QA QB (s.torusLiftT U) j X α₀ α₁ αr U F)
    (ht : t ∈ Set.Icc (-2 : ℝ) 2) (hj : j ≤ A.k)
    (hD : s.IsRealPointDefect hG QA.βd X j
      (C * α₁ * (a0 A / sp A.L A.k j) ^ β * α₀ / 4) δ U (F t) D)
    (hGc : G.carrier ≤ G.complexified) (hC₀ : 0 ≤ C * α₁) (hC : C * α₁ ≤ 1 / 2)
    (hβ : 0 ≤ β) {f : RetainedSmallField.PairOn (N := N) A X → E}
    (hf : HolomorphicOnSet (pairCoords A) (PairManifold A G X) (pairSpace₂ QA j X α₀ α₁) f)
    (hM : ∀ p ∈ pairSpace₂ QA j X α₀ α₁, ‖f p‖ ≤ M)
    (hinv : ∀ p ∈ pairSpace₂ QA j X α₀ α₁, ∀ u, (∀ x ∈ fineSet A X, u x ∈ G.carrier) →
      f (gaugePair A u p) = f p) :
    ‖f (restrictPair A X (s.quadMap ((F t).quadAtCfg U)).U (s.quadMap ((F t).quadAtCfg U)).J) -
      f ((s.pullForms U (s.torusLiftT U) (F t)).pairOn X (s.twoRunAverage U))‖ ≤
      2 * C * α₁ * (a0 A / sp A.L A.k j) ^ β * M := by
  rw [hD.restrictPair_quadMap_eq_gaugePair]
  exact h.norm_sub_le_of_pullBack_comb ht hj hD.A_eq_zero hD.forms hD.second_mem hGc
    hC₀ hC hβ hf hM hinv hD.factor_mem

/-- **Supplement `lem:regular-real-points`(iii)–(iv) for functions of quadruples** under
`eq:regular-conditions`. With the common exponent `β` of the two runs, one correction gives
representatives on the closed disc and the quadruple identity on `X` at one. Every function of
these quadruples holomorphic in the parameter and bounded by `M` on the open disc changes by at
most `2C α₁ (a₀/a_j)^{min(β,1-β)} M`. The constants are chosen before the family. -/
theorem exists_quadruple_comparison_of_isRegularFamily (hG : G.LieInput) (hGc : IsClosed G.mats) :
    ∃ r > (0 : ℝ), ∀ (h : ℕ) [NeZero h], ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (β t₀ : ℝ),
    β ∈ Set.Ioo (0 : ℝ) 1 → 0 < t₀ → ∃ c C : ℝ, c ∈ Set.Ioc (0 : ℝ) t₀ ∧ 4 ≤ C ∧
    ∀ {A : SeqDom} [NeZero (hS A)] [NeZero A.mT] (_ : hS A = h)
      (s : A.IsLocalShift) (QA : PairSetting hG A) (QB : PairSetting hG s.fine)
      (j : ℕ) (X : Set (Tor (ellT A.L A.mT))) (α₀ α₁ αr : ℝ)
      (U : Config N (SequenceAverages.N0 s.fine)) (F : ℂ → BaseForms N s.fine) (t : ℝ),
      QA.βd = β → QB.βd = β → s.IsRegularFamily QA QB (s.torusLiftT U) j X α₀ α₁ αr U F →
      1 ≤ j → j ≤ A.k → 0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ αr →
      RegularConditions N A.L r c C α₁ αr → t ∈ Set.Icc (-2 : ℝ) 2 →
      ∃ D : BaseForms N A, s.IsRealPointDefect hG β X j
        (C * α₁ * (a0 A / sp A.L A.k j) ^ min β (1 - β) * α₀ / 4)
        (C₁ / 2 * (a0 s.fine / sp A.L A.k j) * α₁) U (F t) D ∧
      (∀ w : ℂ, C * α₁ * (a0 A / sp A.L A.k j) ^ min β (1 - β) * ‖w‖ ≤ 1 →
        PairSpaceRep QA j X α₀ α₁ α₀
          (((s.pullForms U (s.torusLiftT U) (F t)).comb w D).pairOn X (s.twoRunAverage U))
          (restrictSupport A (fineSet A X) (s.twoRunAverage U))
          (restrictForm A X (s.pullForms U (s.torusLiftT U) (F t)).A)) ∧
      (s.quadMap ((F t).quadAtCfg U)).EqOn
        ((((s.pullForms U (s.torusLiftT U) (F t)).comb 1 D).quadAtCfg (s.twoRunAverage U)).gauge
          (s.twoRunSiteFactor U (F t).A)) (fineSet A X) ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : Quad A N → E) (M : ℝ),
        DifferentiableOn ℂ
          (fun w ↦ f (((s.pullForms U (s.torusLiftT U) (F t)).comb w D).quadAtCfg
            (s.twoRunAverage U)))
          {w | C * α₁ * (a0 A / sp A.L A.k j) ^ min β (1 - β) * ‖w‖ < 1} →
        (∀ w : ℂ, C * α₁ * (a0 A / sp A.L A.k j) ^ min β (1 - β) * ‖w‖ < 1 →
          ‖f (((s.pullForms U (s.torusLiftT U) (F t)).comb w D).quadAtCfg
            (s.twoRunAverage U))‖ ≤ M) →
        ‖f (((s.pullForms U (s.torusLiftT U) (F t)).comb 1 D).quadAtCfg (s.twoRunAverage U)) -
          f ((s.pullForms U (s.torusLiftT U) (F t)).quadAtCfg (s.twoRunAverage U))‖ ≤
            2 * C * α₁ * (a0 A / sp A.L A.k j) ^ min β (1 - β) * M := by
  obtain ⟨r, hr, H⟩ := exists_current_defect_of_isRegularFamily hG hGc
  refine ⟨r, hr, fun h _ ↦ ?_⟩
  obtain ⟨C₁, hC₁, H₁⟩ := H h
  refine ⟨C₁, hC₁, fun β t₀ hβ ht₀ ↦ ?_⟩
  obtain ⟨c, C, hc, hC, H₂⟩ := H₁ β t₀ hβ ht₀
  refine ⟨c, C, hc, hC, ?_⟩
  intro A _ _ hh s QA QB j X α₀ α₁ αr U F t hA hB hreg hj hjk h₀ h₁ hr' hR ht
  obtain ⟨D, hD⟩ := H₂ hh s QA QB j X α₀ α₁ αr U F t hB hreg hj hjk h₀ h₁ hr' hR ht
  refine ⟨D, hD, ?_, hD.quadMap_eqOn_gauge, ?_⟩
  · subst β
    exact hreg.pullBack_rep_comb ht hjk hD.A_eq_zero hD.forms hD.second_mem
  · intro E _ _ f M hf hM
    exact BaseForms.norm_sub_le_of_quadAtCfg_comb _ _ D
      (mul_nonneg (by linarith only [hC]) h₁) hR.mul_le_half
      (le_min hβ.1.le (sub_nonneg.mpr hβ.2.le)) hf hM

end Lattices.SeqDom.IsLocalShift

end CoreLean
