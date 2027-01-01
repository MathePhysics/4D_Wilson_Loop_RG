module

public import CoreLean.WilsonLoop.Core.AffinePairSchwarz
import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
import CoreLean.WilsonLoop.Core.CurrentLinearPart
public import CoreLean.WilsonLoop.Core.DivergenceFormsAffine
public import CoreLean.WilsonLoop.Core.DivergenceFormsGrid
import CoreLean.WilsonLoop.Core.DivergenceFormsOfGrid
import CoreLean.WilsonLoop.Core.TwistForms
import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.TwoSlices
import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# Representatives on the affine disc of a regular family

At a real point of Supplement `def:regular-families`, keep the configuration of the pull-back
`eq:pull-back` and vary the three forms of the current by a complex multiple of a correction.

## Main statements

* `pairSpaceRep_comb_of_divergenceFormsOn` preserves a representative on the closed disc
  `η * ‖w‖ ≤ 1` given the two local bounds and Lie algebra membership of the correction.
* `IsRegularFamily.pullBack_rep_comb` applies this to the averaged field and the pull-back.
  `IsRegularFamily.pullBack_rep_comb_of_univ` uses correction forms on the full coarse torus.
* `IsRegularFamily.mem_pairSpace₂_affine`: the affine line of pairs through the pull-back lies in
  `𝔘^{c,A}_j(X; α₀, α₁)` on the closed disc.
* `IsRegularFamily.norm_sub_le_of_pullBack_comb` applies the Schwarz estimate to the resulting
  disc, up to a gauge transformation at one. `IsRegularFamily.norm_sub_le_of_defect` writes the
  pair at one as the pull-back plus the correction of the current, for a compact connected group;
  `IsRegularFamily.norm_sub_le_of_defect_univ` takes correction forms on the full coarse torus.

## Implementation notes

The five bounds only test the remainder on interior bonds. Membership of the current in
`𝔤ᶜ` is required on every bond, so the full-torus version checks the links read by the
backward differences even at the boundary of the domain.

## References

Supplement `eq:pull-back`, `def:regular-families`, `lem:change-of-base`(iii),
`lem:regular-real-points`(iii)–(iv). Core `def:pair-space`, `def:local-divergence-form`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SequenceAverages RetainedSmallField RetainedVariational PairConcrete
  LatticePaths WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {j : ℕ}
  {α₀ α₁ η : ℝ}

section Representative

variable {S : SeqDom} {Q : PairSetting hG S} {X : Set (Tor (ellT S.L S.mT))}
  {U : Config N (SequenceAverages.N0 S)}

/-- At fixed configuration and real part, replacing the current of a representative of Core
`def:pair-space` only requires the new membership and size bounds. Restricting to the supported
configuration and current at the same scale preserves the size exactly. -/
theorem RetainedSmallField.PairSpaceRep.withSecond_restrict {γ γ' : ℝ}
    {q : RetainedSmallField.PairOn (N := N) S X}
    {A : XBonds S X → Matrix (Fin N) (Fin N) ℂ}
    (h : PairSpaceRep Q j X α₀ α₁ γ q (restrictSupport S (fineSet S X) U) A)
    (hj : j ≤ S.k) {J : Form1 N (SequenceAverages.N0 S)}
    (hmem : ∀ b, restrictForm S X J b ∈ G.lieC) (hsize : IsOfSize S hG Q.βd X U j γ' J) :
    PairSpaceRep Q j X α₀ α₁ γ' (q.1, restrictForm S X J)
      (restrictSupport S (fineSet S X) U) A := by
  have hs := isOfSize_restrict S hG Q.βd_pos.le (Set.Subset.refl X) le_rfl hj
    (U' := supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U))
    (fun _ _ hx ↦ configValue_on S _ hx) (J' := formValue S X (restrictForm S X J))
    (fun _ _ hx ↦ formValue_on S _ hx) hsize
  rw [div_self (sp_pos S.Lpos j).ne', one_pow, one_mul] at hs
  exact { h with second_mem := hmem, second_size := hs }

namespace WilsonLoop

variable {F D : BaseForms N S}

omit [NeZero N] in
/-- In Supplement `lem:regular-real-points`(iii) a variation of the current alone leaves the
configuration fixed for every complex parameter. -/
theorem BaseForms.cfg_comb_of_A_eq_zero (hD : D.A = 0) (w : ℂ) :
    (F.comb w D).cfg U = F.cfg U := by
  simp [cfg, comb, hD]

omit [NeZero N] in
/-- The pair of the combined forms in Supplement `lem:regular-real-points`(iii) is the affine
line in the second coordinate through the original pair at zero. -/
theorem BaseForms.pairOn_comb_of_A_eq_zero (hD : D.A = 0) (w : ℂ) :
    (F.comb w D).pairOn X U =
      ((F.pairOn X U).1, (F.pairOn X U).2 + w • restrictForm S X (D.second U)) := by
  unfold pairOn
  rw [cfg_comb_of_A_eq_zero hD]
  exact Prod.ext rfl (funext fun b ↦ F.second_comb w D U b.val.1 b.val.2)

/-- **Representatives throughout the closed disc** of Supplement `lem:regular-real-points`(iii).
The two divergence witnesses use the same real part. The form of the first entry stays `F.A`,
so all the derived bounds of Core `def:pair-space`(iv) remain valid. The condition on `w`
allows the entire plane when `η = 0`. -/
theorem pairSpaceRep_comb_of_divergenceFormsOn (hj : j ≤ S.k) (hA : D.A = 0)
    (hrep : PairSpaceRep Q j X α₀ α₁ α₀ (restrictPair S X (F.cfg U) (F.second U))
      (restrictSupport S (fineSet S X) U) (restrictForm S X F.A))
    (hF : DivergenceFormsOn S hG Q.βd X U j (3 * α₀ / 4) (F.second U) F.K F.ψ F.p)
    (hD : DivergenceFormsOn S hG Q.βd X U j (η * α₀ / 4) (D.second U) D.K D.ψ D.p)
    (hmem : ∀ b : XBonds S X, restrictForm S X (D.second U) b ∈ G.lieC)
    (w : ℂ) (hw : η * ‖w‖ ≤ 1) :
    PairSpaceRep Q j X α₀ α₁ α₀
      (restrictPair S X ((F.comb w D).cfg U) ((F.comb w D).second U))
      (restrictSupport S (fineSet S X) U) (restrictForm S X F.A) := by
  have hs := hF.comb_of_mul_norm_le_one hD hw
  rw [BaseForms.cfg_comb_of_A_eq_zero hA]
  refine hrep.withSecond_restrict hj (J := (F.comb w D).second U) ?_ ⟨hs.nonneg, _, _, _, hs⟩
  intro b
  change (F.comb w D).second U b.val.1 b.val.2 ∈ G.lieC
  rw [BaseForms.second_comb]
  exact (G.lieCSubmodule hG).add_mem (hrep.second_mem b)
    ((G.lieCSubmodule hG).smul_mem w (hmem b))

end WilsonLoop

end Representative

namespace WilsonLoop.SecondEntryForms.IsFormOf

omit [NeZero N] in
/-- The current of forms on a finite domain belongs to `𝔤ᶜ` on an interior bond when the
forward and backward links it reads lie in `G` (Core `eq:divergence-form`). -/
theorem secondEntry_mem_lieC {n : ℕ} [NeZero n] {T : SecondEntryForms N n} {a : ℂ}
    {V : Config N n} {Y : Finset (Site n)} {J : bondsIn Y → Matrix (Fin N) (Fin N) ℂ}
    (h : T.IsFormOf G a V Y J) (hG : G.LieInput) {μ : Fin 4} {x : Site n}
    (hb : (μ, x) ∈ innerBondsIn Y) (hf : V μ x ∈ G.carrier)
    (hbw : ∀ ν, V ν (x - unit n ν) ∈ G.carrier) :
    T.secondEntry a V μ x ∈ G.lieC := by
  have hx := mem_bondsIn.1 (innerBondsIn_subset_bondsIn Y hb)
  refine (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem
    (Ds2_mem_lieC hG hbw ?_) (CoreLean.D0_mem_lieC hG hf (h.ψ_mem _ hx.1) (h.ψ_mem _ hx.2)))
    (h.p_mem _ hb)
  intro ν hν
  obtain ⟨hp, hm⟩ := mem_innerBondsIn.1 hb ν hν
  exact ⟨h.K_mem _ _ _ hp, h.K_mem _ _ _ hm⟩

omit [NeZero N] in
/-- The correction of Supplement `lem:change-of-base`(iii) has its five bounds on the whole
coarse torus. They give the bounds of Core `def:local-divergence-form` on any domain, with the
same transports and the same exponent. -/
theorem divergenceFormsOn_of_univ {S : SeqDom} [NeZero (hS S)] [NeZero S.mT]
    {T : SecondEntryForms N (SequenceAverages.N0 S)} {V : Config N (SequenceAverages.N0 S)}
    {a : ℂ} {J : bondsIn (Finset.univ : Finset (Site (SequenceAverages.N0 S))) →
      Matrix (Fin N) (Fin N) ℂ} {β γ : ℝ}
    (h : T.IsFormOf G a V Finset.univ J)
    (hs : T.IsOfSizeOn (S := ChangeOfBase.grid (hS S) S.mT S.k) V Finset.univ Finset.univ j β γ)
    (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) :
    DivergenceFormsOn S hG β X V j γ (T.secondEntry (aC S) V) T.K T.ψ T.p :=
  h.divergenceFormsOn_of_subset hs (hs.nonneg (Finset.mem_univ 0) (Finset.mem_univ _)) hG
    fun _ _ ↦ Finset.mem_univ _

end WilsonLoop.SecondEntryForms.IsFormOf

namespace Lattices.SeqDom.IsLocalShift.IsRegularFamily

variable {A : SeqDom} {s : A.IsLocalShift} {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
  {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)}
  {X : Set (Tor (ellT A.L A.mT))} {αr t : ℝ} {U : Config N (SequenceAverages.N0 s.fine)}
  {F : ℂ → BaseForms N s.fine} {D : BaseForms N A}

/-- At a real point of Supplement `def:regular-families`, the pull-back `eq:pull-back` supplies
the original representative and the bound `3α₀/4`. A correction of size `ηα₀/4` then gives the
representatives of `lem:regular-real-points`(iii), with real part `M(U)` and first form
`Y_U(A')` throughout the disc. -/
theorem pullBack_rep_comb (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F)
    (ht : t ∈ Set.Icc (-2 : ℝ) 2) (hj : j ≤ A.k) (hA : D.A = 0)
    (hD : DivergenceFormsOn A hG QA.βd X (s.twoRunAverage U) j (η * α₀ / 4)
      (D.second (s.twoRunAverage U)) D.K D.ψ D.p)
    (hmem : ∀ b : XBonds A X, restrictForm A X (D.second (s.twoRunAverage U)) b ∈ G.lieC)
    (w : ℂ) (hw : η * ‖w‖ ≤ 1) :
    PairSpaceRep QA j X α₀ α₁ α₀
      (((s.pullForms U Lt (F t)).comb w D).pairOn X (s.twoRunAverage U))
      (restrictSupport A (fineSet A X) (s.twoRunAverage U))
      (restrictForm A X (s.pullForms U Lt (F t)).A) := by
  have ht' : (t : ℂ) ∈ Metric.ball (0 : ℂ) 4 :=
    ofReal_mem_ball_of_abs_le_half (by norm_num) (by norm_num; exact abs_le.mpr ht)
  exact pairSpaceRep_comb_of_divergenceFormsOn hj hA (h.pullBack_rep _ ht')
    (h.real_pullForms t ht) hD hmem w hw

/-- **The affine disc of pairs at a real point of a regular family** (Supplement
`lem:regular-real-points`(iii)): if the correction `D` has zero first form and its five numbers
are at most `ηα₀/4`, the pairs with the configuration of the pull-back and the current
`f^A_{Π𝔰} + w f^A_D` lie in `𝔘^{c,A}_j(X; α₀, α₁)` for `η|w| ≤ 1`. For `η = 0` this is every `w`.
The values of the current of `D` in `𝔤ᶜ` are assumed at every bond of `X`, since the five numbers
see the interior bonds only. -/
theorem mem_pairSpace₂_affine (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F)
    (ht : t ∈ Set.Icc (-2 : ℝ) 2) (hj : j ≤ A.k) (hA : D.A = 0)
    (hD : DivergenceFormsOn A hG QA.βd X (s.twoRunAverage U) j (η * α₀ / 4)
      (D.second (s.twoRunAverage U)) D.K D.ψ D.p)
    (hmem : ∀ b : XBonds A X, restrictForm A X (D.second (s.twoRunAverage U)) b ∈ G.lieC)
    (w : ℂ) (hw : η * ‖w‖ ≤ 1) :
    (((s.pullForms U Lt (F t)).pairOn X (s.twoRunAverage U)).1,
      ((s.pullForms U Lt (F t)).pairOn X (s.twoRunAverage U)).2 +
        w • restrictForm A X (D.second (s.twoRunAverage U))) ∈ pairSpace₂ QA j X α₀ α₁ := by
  rw [← BaseForms.pairOn_comb_of_A_eq_zero hA]
  exact ⟨_, _, h.pullBack_rep_comb ht hj hA hD hmem w hw⟩

/-- The current of correction forms on the full coarse torus has its values in `𝔤ᶜ` at every bond
of `X` (Supplement `lem:regular-real-points`(iii)). The average `M(U)` has its values in `G` on
the bonds of `X`, as the real part of the pull-back; the backward links are assumed. -/
theorem restrictForm_secondEntry_mem_lieC (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F)
    {T : SecondEntryForms N (SequenceAverages.N0 A)}
    (hT : T.IsFormOf G (aC A) (s.twoRunAverage U) Finset.univ
      (fun b ↦ T.secondEntry (aC A) (s.twoRunAverage U) b.1.1 b.1.2))
    (hbw : ∀ b : XBonds A X, ∀ ν, s.twoRunAverage U ν (b.val.2 - unit _ ν) ∈ G.carrier)
    (b : XBonds A X) :
    restrictForm A X (T.secondEntry (aC A) (s.twoRunAverage U)) b ∈ G.lieC :=
  -- The real part is independent of the family parameter.
  hT.secondEntry_mem_lieC hG (mem_innerBondsIn_univ b.val)
    ((h.pullBack_rep _ I_mem_ball_four).real_mem b) (hbw b)

/-- **The affine representatives from full-torus correction forms** in Supplement
`lem:regular-real-points`(iii). The field on the bonds of `X` comes from the pull-back. Only
the backward links at their first ends need a further check, as supplied by the neighbourhood
in `lem:change-of-base`(iii). -/
theorem pullBack_rep_comb_of_univ [NeZero (hS A)] [NeZero A.mT]
    (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F)
    (ht : t ∈ Set.Icc (-2 : ℝ) 2) (hj : j ≤ A.k)
    {T : SecondEntryForms N (SequenceAverages.N0 A)} {Ccb βΔ : ℝ}
    (hT : T.IsFormOf G (aC A) (s.twoRunAverage U) Finset.univ
      (fun b ↦ T.secondEntry (aC A) (s.twoRunAverage U) b.1.1 b.1.2))
    (hs : T.IsOfSizeOn (S := ChangeOfBase.grid (hS A) A.mT A.k) (s.twoRunAverage U)
      Finset.univ Finset.univ j QA.βd (Ccb * α₁ * (a0 A / sp A.L A.k j) ^ βΔ * α₀ / 4))
    (hbw : ∀ b : XBonds A X, ∀ ν, s.twoRunAverage U ν (b.val.2 - unit _ ν) ∈ G.carrier)
    (w : ℂ) (hw : Ccb * α₁ * (a0 A / sp A.L A.k j) ^ βΔ * ‖w‖ ≤ 1) :
    PairSpaceRep QA j X α₀ α₁ α₀
      (((s.pullForms U Lt (F t)).comb w { A := 0, K := T.K, ψ := T.ψ, p := T.p }).pairOn X
        (s.twoRunAverage U))
      (restrictSupport A (fineSet A X) (s.twoRunAverage U))
      (restrictForm A X (s.pullForms U Lt (F t)).A) :=
  h.pullBack_rep_comb (D := { A := 0, K := T.K, ψ := T.ψ, p := T.p }) ht hj rfl
    (hT.divergenceFormsOn_of_univ hs hG X) (h.restrictForm_secondEntry_mem_lieC hT hbw) w hw

/-- Supplement `lem:regular-real-points`(iv) for the line of (iii). The estimate compares the
pull-back at zero to the gauge transform at one. Identifying that transform with the pair
formed after moving the field is the separate comparison in `lem:change-of-base`(iii). -/
theorem norm_sub_le_of_pullBack_comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : RetainedSmallField.PairOn (N := N) A X → E}
    {v : Site (SequenceAverages.N0 A) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {B Ccb βΔ : ℝ}
    (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F)
    (ht : t ∈ Set.Icc (-2 : ℝ) 2) (hj : j ≤ A.k) (hA : D.A = 0)
    (hD : DivergenceFormsOn A hG QA.βd X (s.twoRunAverage U) j
      (Ccb * α₁ * (a0 A / sp A.L A.k j) ^ βΔ * α₀ / 4) (D.second (s.twoRunAverage U))
      D.K D.ψ D.p)
    (hmem : ∀ b : XBonds A X, restrictForm A X (D.second (s.twoRunAverage U)) b ∈ G.lieC)
    (hGc : G.carrier ≤ G.complexified) (hC₀ : 0 ≤ Ccb * α₁) (hC : Ccb * α₁ ≤ 1 / 2)
    (hβ : 0 ≤ βΔ)
    (hf : HolomorphicOnSet (pairCoords A) (PairManifold A G X) (pairSpace₂ QA j X α₀ α₁) f)
    (hB : ∀ p ∈ pairSpace₂ QA j X α₀ α₁, ‖f p‖ ≤ B)
    (hinv : ∀ p ∈ pairSpace₂ QA j X α₀ α₁, ∀ u, (∀ x ∈ fineSet A X, u x ∈ G.carrier) →
      f (gaugePair A u p) = f p)
    (hv : ∀ x ∈ fineSet A X, v x ∈ G.carrier) :
    ‖f (gaugePair A v (((s.pullForms U Lt (F t)).comb 1 D).pairOn X (s.twoRunAverage U))) -
      f ((s.pullForms U Lt (F t)).pairOn X (s.twoRunAverage U))‖ ≤
        2 * Ccb * α₁ * (a0 A / sp A.L A.k j) ^ βΔ * B := by
  rw [BaseForms.pairOn_comb_of_A_eq_zero hA, one_smul]
  exact hf.norm_sub_le_of_affine_pair_regularDisc hGc hC₀ hC hβ
    (fun w hw ↦ h.mem_pairSpace₂_affine ht hj hA hD hmem w hw.le) hB hinv hv

/-- **The Schwarz estimate at a real point of a regular family** (Supplement
`lem:regular-real-points`(iv)), for a compact connected group: a function on
`𝔘^{c,A}_j(X; α₀, α₁)`, holomorphic, bounded by `B` and invariant under the gauge transformations
of the sites of `X` with values in `G`, changes by at most `2C_cb α₁ (a₀/a_j)^{β_Δ} B` between
the pull-back and the transform by `v` of the pull-back with the current of `D` added. The bound
of `D` and the gauge transformation `v` are assumed here (expected from
`lem:change-of-base`(i), (iii)). -/
theorem norm_sub_le_of_defect [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : RetainedSmallField.PairOn (N := N) A X → E}
    {v : Site (SequenceAverages.N0 A) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {B Ccb βΔ : ℝ}
    (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F)
    (ht : t ∈ Set.Icc (-2 : ℝ) 2) (hj : j ≤ A.k) (hA : D.A = 0)
    (hD : DivergenceFormsOn A hG QA.βd X (s.twoRunAverage U) j
      (Ccb * α₁ * (a0 A / sp A.L A.k j) ^ βΔ * α₀ / 4) (D.second (s.twoRunAverage U))
      D.K D.ψ D.p)
    (hmem : ∀ b : XBonds A X, restrictForm A X (D.second (s.twoRunAverage U)) b ∈ G.lieC)
    (hC₀ : 0 ≤ Ccb * α₁) (hC : Ccb * α₁ ≤ 1 / 2) (hβ : 0 ≤ βΔ)
    (hf : HolomorphicOnSet (pairCoords A) (PairManifold A G X) (pairSpace₂ QA j X α₀ α₁) f)
    (hB : ∀ p ∈ pairSpace₂ QA j X α₀ α₁, ‖f p‖ ≤ B)
    (hinv : ∀ p ∈ pairSpace₂ QA j X α₀ α₁, ∀ u, (∀ x ∈ fineSet A X, u x ∈ G.carrier) →
      f (gaugePair A u p) = f p)
    (hv : ∀ x ∈ fineSet A X, v x ∈ G.carrier) :
    ‖f (gaugePair A v (X := X) (((s.pullForms U Lt (F t)).pairOn X (s.twoRunAverage U)).1,
        ((s.pullForms U Lt (F t)).pairOn X (s.twoRunAverage U)).2 +
          restrictForm A X (D.second (s.twoRunAverage U)))) -
      f ((s.pullForms U Lt (F t)).pairOn X (s.twoRunAverage U))‖ ≤
        2 * Ccb * α₁ * (a0 A / sp A.L A.k j) ^ βΔ * B := by
  simpa only [BaseForms.pairOn_comb_of_A_eq_zero hA, one_smul] using
    h.norm_sub_le_of_pullBack_comb ht hj hA hD hmem G.carrier_le_complexified hC₀ hC hβ hf hB
      hinv hv

/-- **The Schwarz estimate from full-torus correction forms** (Supplement
`lem:regular-real-points`(iv)): `norm_sub_le_of_defect` for the forms `T = (K_Δ, ψ_Δ, p_Δ)` of
`lem:change-of-base`(iii), given on the full coarse torus. Their values in `𝔤ᶜ` and their five
numbers on `X` follow from those on the torus and from the values of `M(U)` in `G` at the backward
links, which are assumed. -/
theorem norm_sub_le_of_defect_univ [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    [NeZero (hS A)] [NeZero A.mT] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : RetainedSmallField.PairOn (N := N) A X → E}
    {v : Site (SequenceAverages.N0 A) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {T : SecondEntryForms N (SequenceAverages.N0 A)} {B Ccb βΔ : ℝ}
    (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F)
    (ht : t ∈ Set.Icc (-2 : ℝ) 2) (hj : j ≤ A.k)
    (hT : T.IsFormOf G (aC A) (s.twoRunAverage U) Finset.univ
      (fun b ↦ T.secondEntry (aC A) (s.twoRunAverage U) b.1.1 b.1.2))
    (hs : T.IsOfSizeOn (S := ChangeOfBase.grid (hS A) A.mT A.k) (s.twoRunAverage U)
      Finset.univ Finset.univ j QA.βd (Ccb * α₁ * (a0 A / sp A.L A.k j) ^ βΔ * α₀ / 4))
    (hbw : ∀ b : XBonds A X, ∀ ν, s.twoRunAverage U ν (b.val.2 - unit _ ν) ∈ G.carrier)
    (hC₀ : 0 ≤ Ccb * α₁) (hC : Ccb * α₁ ≤ 1 / 2) (hβ : 0 ≤ βΔ)
    (hf : HolomorphicOnSet (pairCoords A) (PairManifold A G X) (pairSpace₂ QA j X α₀ α₁) f)
    (hB : ∀ p ∈ pairSpace₂ QA j X α₀ α₁, ‖f p‖ ≤ B)
    (hinv : ∀ p ∈ pairSpace₂ QA j X α₀ α₁, ∀ u, (∀ x ∈ fineSet A X, u x ∈ G.carrier) →
      f (gaugePair A u p) = f p)
    (hv : ∀ x ∈ fineSet A X, v x ∈ G.carrier) :
    ‖f (gaugePair A v (X := X) (((s.pullForms U Lt (F t)).pairOn X (s.twoRunAverage U)).1,
        ((s.pullForms U Lt (F t)).pairOn X (s.twoRunAverage U)).2 +
          restrictForm A X (T.secondEntry (aC A) (s.twoRunAverage U)))) -
      f ((s.pullForms U Lt (F t)).pairOn X (s.twoRunAverage U))‖ ≤
        2 * Ccb * α₁ * (a0 A / sp A.L A.k j) ^ βΔ * B :=
  h.norm_sub_le_of_defect (D := { A := 0, K := T.K, ψ := T.ψ, p := T.p }) ht hj rfl
    (hT.divergenceFormsOn_of_univ hs hG X) (h.restrictForm_secondEntry_mem_lieC hT hbw)
    hC₀ hC hβ hf hB hinv hv

end Lattices.SeqDom.IsLocalShift.IsRegularFamily

end CoreLean
