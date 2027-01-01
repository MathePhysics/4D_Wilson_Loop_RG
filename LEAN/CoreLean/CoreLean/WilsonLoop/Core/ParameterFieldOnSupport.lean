module

public import CoreLean.LAChartReblock
public import CoreLean.WalkSupport
public import CoreLean.RAF34
public import CoreLean.RegularOn
public import CoreLean.WilsonLoop.Core.ExpansionFamilyGrid
public import CoreLean.WilsonLoop.Core.LocalisationAdmissible
public import CoreLean.WilsonLoop.Core.NestedLandauFamily
public import CoreLean.WilsonLoop.Core.NestedScalarProjection
public import CoreLean.WilsonLoop.Core.OldSeqConstraints
public import CoreLean.WilsonLoop.Core.ParameterFieldAtOne
public import CoreLean.WilsonLoop.Core.SupportBackgroundReblock

/-!
# The field with parameters of a configuration on a support

The fields of the chain are formed with the walks of a sequence whose Dirichlet domain is a small
neighbourhood of `Ω₁`, at a configuration which is regular and critical on a support `W` only, and
the identities of the chain are stated with the background field of `W` (Core, `def:chain-fields`,
`thm:background-field`(ii), `prop:chain-real`).  At the parameters `(1, …, 1)` the two are the same:

* the field reads the configuration on the sites of the walks only, so it is that of a
  configuration on the whole lattice which is regular everywhere
  (`ParameterFamilies.field_congr_of_enl_subset`);
* for this one it is the critical solution with the Dirichlet domain of the walks
  (`ParameterFamilies.field_one_eq_retainedCriticalSolution`), which does not depend on the block
  size (`RetainedUnit.criticalSolution_chartReblock`);
* the background field of `W` is this critical solution at the rows which vanish off the smaller
  domain (`IsLandauFamilyOn.eqOn_retainedCriticalSolution`).

## Main statements

* `ParameterFamilies.field_one_eq_criticalSolution_of_reblock`: the field at the parameters one is
  the critical solution of a chart with another block size.
* `ParameterFamilies.field_one_eq_landauFamily`: it is the background field of the support.
* `ParameterFamilies.exists_field_one_eq_landauFamily`: the numbers with which this holds for every
  configuration of a support with small regularity constants.

## References

* Core, `def:parameter-operators`, `prop:parameter-field`, `thm:critical`, `thm:support`,
  `lem:nested-dirichlet`, `def:chain-fields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology
open Filter

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies
  RetainedVariational RetainedUnit SequenceOperators BlockFormDirichlet PairConcrete RetainedGauge
  SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {m n mw m₁ : ℕ}
  {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {hm₁ : m₁ ≤ S.mM} {κ : ℝ}
  {E : ParameterFamilies (walkSeq S n mw hmw hC) hG m n κ} {Yc : Set (Tor (ellT S.L S.mT))}
  {σ : Finset (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
  {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "T" => walkSeq S n mw hmw hC
local notation "S₁" => oldSeq (reblockOf S m₁ hm₁) n

/-- **The field at the parameters one is the critical solution of a chart with another block size**
(Core, `prop:parameter-field`, `thm:critical`(iii), `def:sequence`): the walks have the block size
`L^{m_w}`, and the chart `d` of `thm:critical` the block size `L^{m₁}`. -/
theorem field_one_eq_criticalSolution_of_reblock (hκ : 0 < κ) (hmT : 2 ≤ S.mT) (hγ : 0 ≤ E.γ)
    (hσ : (σ : Set (Tor (ellT S.L S.mT))) = WalkFamilies.paramCubes (S := T) m n Yc)
    (h : E.IsDefinedAt Yc σ (fun _ ↦ 1) (Quad.ofPair V (current (aC T) hG V)))
    (hex : E.ExpandsAt (Quad.ofPair V (current (aC T) hG V)))
    {d : RetainedCriticalSolutionData (S := S₁) hG V α₀ a₄ B_H C₆ E.ΩD}
    (hd : RetainedCriticalSupportedFacts d a₅ B₅) (ha₄ : 0 < a₄) (hBH : 0 ≤ B_H)
    (hcrit : SupportedCriticalField S₁ hG ((S₁).ef ⁻¹' E.ΩD)
      (restrictSupport S₁ ((S₁).ef ⁻¹' E.ΩD) V))
    {𝔟 : LBond T → Mat} (hb : ∀ c, 𝔟 c ∈ G.lieC) (hs : E.IsSmallData Yc σ 1 𝔟)
    (h4 : B_H * retainedTripleSetLayerNorm (ZSigma E.hD m n Yc (σ : Set (Tor (ellT S.L S.mT)))) (fun _ ↦ 1) (rowsOf _ 𝔟) ≤ a₄) :
    E.field Yc σ (fun _ ↦ 1) (Quad.ofPair V (current (aC T) hG V)) 𝔟 =
      retainedCriticalSolution d fun c ↦ 𝔟 c.val := by
  obtain ⟨-, hproj, hzero⟩ := hd.conf.2.2 hcrit
  let d' : RetainedCriticalSolutionData (S := T) hG V α₀ a₄ B_H C₆ E.ΩD :=
    chartReblock hG S n d mw hmw
  have hB : d'.B = B_H := hd.lift
  have he : retainedCriticalSolution d' = retainedCriticalSolution d :=
    criticalSolution_chartReblock hG S n d mw hmw
  have hg : retainedSecondProjectedGreen (S := T) hG E.ΩD V (current (aC T) hG V) =
      retainedSecondProjectedGreen (S := S₁) hG E.ΩD V (current (aC S₁) hG V) :=
    (secondGreen_reblock (ΩD := E.ΩD) hG S n mw hmw V _).trans
      (secondGreen_reblock (ΩD := E.ΩD) hG S n m₁ hm₁ V _).symm
  have key := E.field_one_eq_retainedCriticalSolution hκ hmT hγ hσ h hex
    (WalkLocal.retained_divergence_value_only_current _ _) (d := d') ha₄ (hBH.trans_eq hB.symm)
    (fun b hbl hbs ↦ (congrArg (fun F ↦ AnalyticAt ℂ F b) he).mpr
      (hd.sol b hbl (by rw [hd.lift, ← hB]; exact hbs)).1)
    ((LinearMap.congr_fun hg (current (aC T) hG V)).trans hproj) ((congrFun he 0).trans hzero) hb hs
    (by rw [hB]; exact h4)
  exact key.trans (congrFun he _)

/-- **The field at the parameters one is the background field of the support** (Core,
`def:chain-fields` at the parameters `(1, …, 1)`, `thm:background-field`(ii)).

The families have the Dirichlet domain `Ω_D ⊆ W`, and `W_p` contains the sites of their walks.  The
quadruple `Φ` of the field agrees on `W_p` with the pair of a configuration `V` which is defined and
regular on the whole lattice, such as the continuation of the configuration of a support by `1`, and
`d` is the chart of `thm:critical` at `V` with the domain `Ω_D`.  Let `φ` be the background field of
`W` at a base `U` which agrees with `V` near `Ω_D`, on a small polydisc, and let `B` be a row of
the polydisc which vanishes off the bonds of the layers of `Ω_D`.  Then the field at the data
`𝖻(e^{iB}V₀', V₀')` is `φ(B)`, where `V₀'` are data which agree with those of `φ` on the bonds of
the layers of `Ω_D`, such as the averages of `V`. -/
theorem field_one_eq_landauFamily (hκ : 0 < κ) (hmT : 2 ≤ S.mT) (hγ : 0 ≤ E.γ)
    (hσ : (σ : Set (Tor (ellT S.L S.mT))) = WalkFamilies.paramCubes (S := T) m n Yc)
    -- the quadruple of the field and the pair of `V`
    {Φ : Quad T N} (hΦ : E.IsDefinedAt Yc σ (fun _ ↦ 1) Φ)
    (h : E.IsDefinedAt Yc σ (fun _ ↦ 1) (Quad.ofPair V (current (aC T) hG V)))
    {Wp : Set (Site (SequenceAverages.N0 S))} (hWp : IsWalkSupport S n mw E.RW E.ΩD Wp)
    (hΦV : Φ.EqOn (Quad.ofPair V (current (aC T) hG V)) Wp)
    (hex : E.ExpandsAt (Quad.ofPair V (current (aC T) hG V)))
    -- the chart at `V`
    {d : RetainedCriticalSolutionData (S := S₁) hG V α₀ a₄ B_H C₆ E.ΩD}
    (hd : RetainedCriticalSupportedFacts d a₅ B₅) (ha₄ : 0 < a₄) (hBH : 0 ≤ B_H)
    (hcrit : SupportedCriticalField S₁ hG ((S₁).ef ⁻¹' E.ΩD)
      (restrictSupport S₁ ((S₁).ef ⁻¹' E.ΩD) V))
    -- the background field of the support
    {W : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {V₀ V₀' : LBond S₁ → (Matrix (Fin N) (Fin N) ℂ)ˣ} {r B₆ r₀ Ccf : ℝ}
    {φ : (LBond S₁ → Mat) → Form1 N (SequenceAverages.N0 S)}
    (hφ : IsLandauFamilyOn S₁ hG W V₀ U r B₆ φ) (hΩW : E.ΩD ⊆ W) (hm : 2 ≤ m₁)
    (hRM : 2 * S.L ≤ (S₁).R * S.L ^ m₁)
    (hR : RsD S₁ hG (fun _ ↦ True) (fun W : Matˣ ↦ LogM (W : Mat)) U 1
        ((S₁).ef ⁻¹' E.ΩD) =
      RsD S₁ hG (fun _ ↦ True) (fun W : Matˣ ↦ LogM (W : Mat)) U 1 ((S₁).ef ⁻¹' W))
    (hU : ∀ i x, x ∈ nearD S₁ ((S₁).ef ⁻¹' E.ΩD) → U i x = V i x)
    (hV : ∀ c ∈ retainedLayerBonds S₁ E.ΩD, V₀ c = V₀' c)
    (hV₀ : RetainedBackgroundConstraintAt V₀' r₀ Ccf)
    (hreal : ∀ B : LBond S₁ → Mat, ‖B‖ < r₀ → (∀ c, B c ∈ G.lie) →
      ∀ c, retainedBackgroundConstraint V₀' B c ∈ G.lie)
    (hCcf : 0 ≤ Ccf) (hB₆ : 0 ≤ B₆) (hr : r < Real.log 2) (hr₀ : r < r₀)
    (hr₄ : B_H * (Ccf * r) ≤ a₄) (hr₅ : B₆ * r ≤ a₅)
    (hrs : Real.exp (112 * κ) * (Ccf * r) ≤ E.c₁₂)
    -- the row, and the data of the field
    {B : LBond S₁ → Mat} (hB : B ∈ rowPolydiscC G (LBond S₁) r)
    (hB₀ : ∀ c ∉ retainedLayerBonds S₁ E.ΩD, B c = 0) {𝔟 : LBond T → Mat}
    (h𝔟 : ∀ c : LBond T, c.val.2.1 ∈ ZSigma E.hD m n Yc (σ : Set (Tor (ellT S.L S.mT))) →
      𝔟 c = retainedBackgroundConstraint V₀' B c) :
    E.field Yc σ (fun _ ↦ 1) Φ 𝔟 = φ B := by
  let 𝔠 : LBond T → Mat := retainedBackgroundConstraint V₀' B
  have h𝔠 : ∀ c, 𝔠 c ∈ G.lieC := retainedBackgroundConstraint_mem_lieC hV₀ hreal hG hr₀ hB
  have hn : retainedTripleSetLayerNorm (ZSigma E.hD m n Yc (σ : Set (Tor (ellT S.L S.mT)))) (fun _ ↦ 1) (rowsOf _ 𝔠) ≤ Ccf * r := by
    refine (retainedTripleSetLayerNorm_le _ _ _
      (mul_nonneg hCcf ((norm_nonneg B).trans hB.2))).2 fun c ↦ ?_
    have h1 := ((hV₀.2.1 _ (hB.2.trans hr₀.le)).2.2 c.val).trans (mul_le_mul_of_nonneg_left hB.2 hCcf)
    refine le_trans (le_of_eq ?_) h1
    simp only [rowsOf, retainedAverageLayerWeight, one_mul, neg_neg, Real.rpow_one]
    rfl
  have hs : E.IsSmallData Yc σ 1 𝔠 := ⟨fun c _ ↦ h𝔠 c, by
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans hrs⟩
  have hs' : E.IsSmallData Yc σ 1 𝔟 := ⟨fun c hc ↦ (h𝔟 c hc).symm ▸ h𝔠 c, by
    have e : rowsOf (ZSigma E.hD m n Yc (σ : Set (Tor (ellT S.L S.mT)))) 𝔟 = rowsOf _ 𝔠 :=
      funext fun c ↦ h𝔟 c.val c.prop
    exact (congrArg (fun r ↦ 1 * Real.exp (112 * κ) *
      retainedTripleSetLayerNorm _ (fun _ ↦ 1) r) e).le.trans hs.le⟩
  rw [field_congr_of_enl_subset (fun q hq r hr ↦ hWp.enl_subset hq hr) hΦ h hΦV (fun _ _ ↦ rfl) hs'
      hs h𝔟,
    field_one_eq_criticalSolution_of_reblock hκ hmT hγ hσ h hex hd ha₄ hBH hcrit h𝔠 hs
      ((mul_le_mul_of_nonneg_left hn hBH).trans hr₄)]
  exact (hφ.eqOn_retainedCriticalSolution hd E.isWide hΩW hm hRM hR hU hV hV₀ hreal hCcf hB₆ hBH hr hr₀
    hr₄ hr₅ ⟨hB, hB₀⟩).symm

/-! ### The continuation of the configuration of a support -/

/-- **The sites whose bonds and plaquettes lie in `Z`**, with those of the current at their
bonds. -/
def innerSites (S : SeqDom) (Z : Set (Site (SequenceAverages.N0 S))) :
    Set (Site (SequenceAverages.N0 S)) :=
  {x | ∀ z, dist (S.ef z) (S.ef x) ≤ 2 * a0 S → z ∈ Z}

/-- A set of sites contains its inner sites. -/
theorem innerSites_subset {S : SeqDom} {Z : Set (Site (SequenceAverages.N0 S))} :
    innerSites S Z ⊆ Z := fun x hx ↦
  hx x (by rw [dist_self]; exact mul_nonneg zero_le_two (a0_pos S).le)

/-- A set which contains the neighbourhoods of the walk cubes with the radius `R_W + 1` has inner
sites which contain those with the radius `R_W`. -/
theorem _root_.CoreLean.WalkFamilies.IsWalkSupport.innerSites {S : SeqDom} {n mw RW : ℕ}
    {ΩD : Set (Tor (ellT S.L S.mT))} {Z : Set (Site (SequenceAverages.N0 S))}
    (h : IsWalkSupport S n mw (RW + 1) ΩD Z) : IsWalkSupport S n mw RW ΩD (innerSites S Z) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha (j : ℕ) : a0 S ≤ ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k j := by
    have h1 : (1 : ℝ) ≤ ((S.L ^ mw : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
    have h2 : a0 S ≤ sp S.L S.k j :=
      le_mul_of_one_le_left (eta_pos S.Lpos).le (one_le_pow₀ hL)
    exact h2.trans (le_mul_of_one_le_left (Lattices.sp_pos S.Lpos j).le h1)
  have key {j : ℕ} {x z : Site (SequenceAverages.N0 S)} {v : Tor (ellT S.L S.mT)}
      (hx : dist (S.ef x) v ≤ 2 * ((RW : ℝ) + 12) * (((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k j))
      (hz : dist (S.ef z) (S.ef x) ≤ 2 * a0 S) :
      dist (S.ef z) v ≤ 2 * (((RW + 1 : ℕ) : ℝ) + 12) * (((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k j) := by
    push_cast
    push_cast at hx
    have := ha j
    push_cast at this
    linarith only [dist_triangle (S.ef z) (S.ef x) v, hx, hz, this]
  exact ⟨fun x v hv hx z hz ↦ h.near_domain z v hv (key hx hz),
    fun j hj hjn x v hv hx z hz ↦ h.near_layer j hj hjn z v hv (key hx hz)⟩

omit [NeZero N] in
/-- **The pair of a configuration and that of its continuation by `1` off `Z` agree on the inner
sites of `Z`**. -/
theorem eqOn_ofPair_retainedBaseGaugeExtension {S : SeqDom}
    (Z : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S)) :
    (Quad.ofPair U (current (aC S) hG U) : Quad S N).EqOn
      (Quad.ofPair (retainedBaseGaugeExtension (S := S) Z U)
        (current (aC S) hG (retainedBaseGaugeExtension (S := S) Z U))) (innerSites S Z) := by
  classical
  have hUV (ν : Fin 4) (y) (hy : y ∈ Z) (hy' : y + unit _ ν ∈ Z) :
      U ν y = retainedBaseGaugeExtension (S := S) Z U ν y := (ite_eq_left ⟨hy, hy'⟩).symm
  refine ⟨fun _ _ ↦ rfl, fun μ x hx hx' ↦ ⟨hUV μ x (innerSites_subset hx) (innerSites_subset hx'),
    current_eq_of_interior S hG hUV ?_⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩
  have ha := a0_pos S
  have hadd (ν : Fin 4) : x + unit _ ν ∈ Z := hx _ (by linarith only [ha, dist_ef_add_unit x ν])
  have hsub (ν : Fin 4) : dist (S.ef (x - unit _ ν)) (S.ef x) ≤ a0 S := by
    rw [dist_comm]; exact dist_ef_sub_unit x ν
  refine ⟨⟨innerSites_subset hx, hadd μ⟩, fun ν _ ↦ ⟨⟨innerSites_subset hx, hadd μ, hadd ν, ?_⟩,
    ⟨hx _ (by linarith only [ha, hsub ν]), hx _ ?_, by rw [sub_add_cancel]; exact innerSites_subset hx,
      by rw [add_right_comm, sub_add_cancel]; exact hadd μ⟩⟩⟩
  · exact hx _ (dist_ef_add_two S x μ ν)
  · linarith only [dist_triangle (S.ef (x - unit _ ν + unit _ μ)) (S.ef (x - unit _ ν)) (S.ef x),
      hsub ν, dist_ef_add_unit (S := S) (x - unit _ ν) μ]

/-! ### The admissibility of a background on a sequence without domains above `n` -/

/-- A sequence with no domain above the order `n` may be reblocked before it is truncated. -/
theorem walkSeq_retainedBaseReblock_eq {Q : SeqDom} {n w m : ℕ} (hQ : ∀ j, n < j → Q.Ω j = ∅)
    (hwm : w ≤ m) (hm : m ≤ Q.mM) (hCm : RetainedBaseCells Q m) (hC' : RetainedBaseCells _ w)
    (hC : RetainedBaseCells Q w) :
    walkSeq (retainedBaseReblock Q m hm hCm) n w hwm hC' =
      retainedBaseReblock Q w (hwm.trans hm) hC := by
  have key : ∀ P : SeqDom, oldSeq Q n = P → ∀ (hP : w ≤ P.mM) (hCP : RetainedBaseCells P w),
      walkSeq (retainedBaseReblock Q m hm hCm) n w hwm hC' = retainedBaseReblock P w hP hCP := by
    rintro _ rfl hP hCP
    dsimp only [walkSeq, retainedBaseReblock, oldSeq]
    congr 1
    rw [mul_assoc, ← pow_add, show Q.mM - m + (m - w) = Q.mM - w by omega]
  exact key Q (oldSeq_eq_self hQ) _ hC

omit [NeZero N] in
/-- The bounds of a field on the old sequence are its bounds on the sequence, if this has no domain
above the order `n`. -/
theorem baseFieldBounds_of_oldSeq {S : SeqDom} {n : ℕ} (hS : ∀ j, n < j → S.Ω j = ∅)
    {W : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)} {α : ℝ}
    (h : RetainedBaseFieldBounds (S := oldSeq S n) hG W U α) :
    RetainedBaseFieldBounds (S := S) hG W U α := by
  intro j hj
  have hmem {x : Site (SequenceAverages.N0 S)} (hx : x ∈ S.toDomSeq.Ω j) :
      x ∈ (oldSeq S n).toDomSeq.Ω j := by
    refine (oldSeq S n).mem_toDomSeq_Ω.2 ?_
    have hx' := S.mem_toDomSeq_Ω.1 hx
    by_cases hjn : j ≤ n
    · rw [oldSeq_Ω_le S hjn]
      exact hx'
    · rw [hS j (not_le.1 hjn)] at hx'
      exact hx'.elim
  exact ⟨fun μ ν x hP ↦ (h j hj).1 μ ν x ⟨⟨hP.1.1, hmem hP.1.2⟩, ⟨hP.2.1.1, hmem hP.2.1.2⟩,
      ⟨hP.2.2.1.1, hmem hP.2.2.1.2⟩, ⟨hP.2.2.2.1, hmem hP.2.2.2.2⟩⟩,
    fun μ x hx hx' h6 ↦ (h j hj).2 μ x ⟨hx.1, hmem hx.2⟩ ⟨hx'.1, hmem hx'.2⟩ h6⟩

omit [NeZero N] in
/-- **The background is admissible for the walks of a sequence without domains above `n`** (Core
`lem:background-admissible`): `LocalisationWalkConstants.AdmitsBackground` for the sequence `Q` with
`Ω_j = ∅` for `j > n`, regarded with the block size of the walks.  The factor `L` between the block
sizes makes the torus large in comparison with the sequence regarded with the block size `M/L`. -/
theorem _root_.CoreLean.WilsonLoop.LocalisationWalkConstants.AdmitsBackground.of_forall_eq_empty
    {L : ℕ} {W : LocalisationWalkConstants L} {c : ℝ} (h : W.AdmitsBackground hG c) {Q : SeqDom}
    {n : ℕ} (hQ : ∀ j, n < j → Q.Ω j = ∅) (hQL : Q.L = L) (hn : n ≤ Q.k) (hR27 : 27 ≤ Q.R)
    (hb : (20 + 2 * (200 * L)) * L * L ^ W.w * L ≤ L ^ Q.mM) (hw : W.w ≤ Q.mM)
    (hC : RetainedBaseCells Q W.w)
    (hM : 12 ≤ (retainedBaseReblock Q W.w hw hC).L ^ (retainedBaseReblock Q W.w hw hC).mM)
    (hR : 12 * (retainedBaseReblock Q W.w hw hC).L ≤ (retainedBaseReblock Q W.w hw hC).R)
    {ΩD : Set (Tor (ellT Q.L Q.mT))} (hD : GridDirichlet (retainedBaseReblock Q W.w hw hC) hM hR ΩD)
    (hwide : Q.IsWide ΩD) {Wp : Set (Site (SequenceAverages.N0 Q))}
    (hWp : IsWalkSupport Q n W.w (200 * L) ΩD Wp) {U : Config N (SequenceAverages.N0 Q)} {α γ : ℝ}
    (hα : 0 ≤ α) (hαc : α ≤ c) (hU : LatticeKappa.IsGField G U)
    (hUb : RetainedBaseFieldBounds (S := Q) hG Wp U α) (hγ : (L : ℝ) ^ 3 * α < γ) :
    IsWalkGaugeField G (retainedBaseReblock Q W.w hw hC) ΩD W.aw U ∧
      WalkFamilies.Admissible hD (200 * L)
        (QXT (hM := hM) (hR := hR) G W.ccube W.cE (50 * L) γ (1/2)) Set.univ
        (Quad.ofPair U (current (aC (retainedBaseReblock Q W.w hw hC)) hG U)) := by
  have hL28 := W.hL
  have hL0 : 0 < L := by omega
  -- the block size `M/L`
  have hwm : W.w + 1 ≤ Q.mM := by
    refine (Nat.pow_le_pow_iff_right (show 1 < L by omega)).1 (le_trans ?_ hb)
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) hL0))
  obtain ⟨m, hm⟩ : ∃ m, Q.mM = m + 1 := ⟨Q.mM - 1, by omega⟩
  have hmQ : m ≤ Q.mM := by omega
  have hwm' : W.w ≤ m := by omega
  have hCm : RetainedBaseCells Q m := retained_base_cells hmQ
  let A := retainedBaseReblock Q m hmQ hCm
  have hAb : (20 + 2 * (200 * L)) * L * L ^ W.w ≤ L ^ A.mM := by
    rw [hm, pow_succ] at hb
    exact Nat.le_of_mul_le_mul_right hb hL0
  have h10 : 10 * A.L ^ A.mM < A.L ^ A.mT := by
    change 10 * Q.L ^ m < Q.L ^ Q.mT
    rw [hQL]
    have h1 : L ^ (m + 1) ≤ L ^ Q.mT := Nat.pow_le_pow_right hL0 (hm ▸ Q.mM_le)
    refine lt_of_lt_of_le ?_ h1
    rw [pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos hL0)
  have hAR : 27 ≤ A.R :=
    hR27.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (hQL ▸ hL0 : 0 < Q.L)))
  have hCA : RetainedBaseCells (oldSeq A n) W.w := retained_base_cells hwm'
  have key : ∀ T' : SeqDom, walkSeq A n W.w hwm' hCA = T' → ∀ (hM' : 12 ≤ T'.L ^ T'.mM)
      (hR' : 12 * T'.L ≤ T'.R) {ΩD : Set (Tor (ellT T'.L T'.mT))} (hD : GridDirichlet T' hM' hR' ΩD),
      T'.IsWide ΩD → ∀ {Wp : Set (Site (SequenceAverages.N0 T'))},
      IsWalkSupport T' n W.w (200 * L) ΩD Wp → ∀ {U : Config N (SequenceAverages.N0 T')},
      LatticeKappa.IsGField G U → RetainedBaseFieldBounds (S := T') hG Wp U α →
      IsWalkGaugeField G T' ΩD W.aw U ∧ WalkFamilies.Admissible hD (200 * L)
        (QXT (hM := hM') (hR := hR') G W.ccube W.cE (50 * L) γ (1/2)) Set.univ
        (Quad.ofPair U (current (aC T') hG U)) := by
    rintro _ rfl hM' hR' ΩD hD hwide Wp hWp U hU hUb
    have hw' : A.IsWide ΩD := hwide.imp_right fun hx x ⟨y, hy, hd⟩ ↦ hx x ⟨y, by
      by_cases h1 : 1 ≤ n
      · change y ∈ (oldSeq A n).Ω 1
        rwa [oldSeq_Ω_le A h1]
      · rw [show A.Ω 1 = ∅ from hQ 1 (not_le.1 h1)] at hy
        exact hy.elim, hd⟩
    refine h (S := A) hQL hn hAR hAb h10 hwm' hM' hR' hD hw' ⟨hWp.near_domain, fun j hj hjn x v hv hd ↦
      hWp.near_layer j hj hjn x v ?_ hd⟩ U hα hαc hU ?_ hγ
    · change v ∈ (oldSeq A n).Ω j
      rwa [oldSeq_Ω_le A hjn]
    · exact baseFieldBounds_of_oldSeq (S := A) hQ hUb
  exact key _ (walkSeq_retainedBaseReblock_eq hQ hwm' hmQ hCm hCA hC) hM hR hD hwide
    ⟨hWp.near_domain, hWp.near_layer⟩ hU hUb

/-! ### The sizes and the pair of a support -/

/-- **The conditions on the sizes**: a sequence whose block size is above the walk block has room for
the propagators with the block size `L^{m₁}` and the range `R₁`, if `L^w` dominates them. -/
theorem _root_.CoreLean.SeqDom.sizes_of_walkBlock_le {S : SeqDom} {L m₁ R₁ w : ℕ} {ϱ : ℝ}
    (hSL : S.L = L) (hL : 28 ≤ L) (hR : 27 ≤ S.R) (hw : w ≤ S.mM)
    (hpow : (24 + 5 * R₁) * L ^ m₁ + ⌈ϱ⌉₊ ≤ L ^ w)
    (hb : (20 + 2 * (200 * L)) * L * L ^ w * L ≤ L ^ S.mM) :
    m₁ ≤ w ∧ 2 ≤ S.mT ∧ 2 * S.L ≤ S.R * S.L ^ S.mM ∧ 10 * S.L ^ m₁ < S.L ^ S.mT ∧
      16 ≤ ellT S.L S.mT ∧ ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
  subst hSL
  have hL0 := S.Lpos
  have hwM : S.L ^ w ≤ S.L ^ S.mM := Nat.pow_le_pow_right hL0 hw
  have hMT : S.L ^ S.mM ≤ S.L ^ S.mT := Nat.pow_le_pow_right hL0 S.mM_le
  have hm := Nat.pow_pos (n := m₁) hL0
  have h24 : 24 * S.L ^ m₁ ≤ (24 + 5 * R₁) * S.L ^ m₁ := Nat.mul_le_mul_right _ (by omega)
  have hLM : S.L ≤ S.L ^ S.mM := by
    refine le_trans ?_ hb
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by omega) hL0) (Nat.pow_pos hL0))
  refine ⟨(Nat.pow_le_pow_iff_right (show 1 < S.L by omega)).1 (by omega), ?_,
    Nat.mul_le_mul (by omega) hLM, by omega, ?_, ?_⟩
  · refine le_trans ?_ S.mM_le
    refine (Nat.pow_le_pow_iff_right (show 1 < S.L by omega)).1 (le_trans ?_ hb)
    rw [pow_two]
    refine Nat.mul_le_mul_right _ ((Nat.le_mul_of_pos_left _ (by omega)).trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL0)))
  · have h3 : (8 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by
      exact_mod_cast (show 8 ≤ S.L ^ S.mT by omega)
    change 16 ≤ 2 * (S.L : ℝ) ^ S.mT
    linarith only [h3]
  · refine (Nat.le_ceil ϱ).trans ?_
    have h1 : ⌈ϱ⌉₊ ≤ S.R * S.L ^ S.mM :=
      ((Nat.le_add_left _ _).trans hpow).trans (hwM.trans (Nat.le_mul_of_pos_left _ (by omega)))
    exact_mod_cast h1

/-- **The pair of a configuration on a support is admissible for the walks** (Core,
`lem:argument-admissible` for a configuration with its own current, `prop:parameter-field`), for the
sequence cut at the order `n`.  Let the
gauge field `U` be regular on a set `Z` which contains the neighbourhoods of the walk cubes, and let
`V` be its continuation by `1`.  Then the families expand the operators at the pair of `V`, and the
conditions of `prop:parameter-field` hold at the pair of `V` and at that of every configuration `U'`
with values in `Gᶜ` which is `U` on the bonds of `Z`.  The two pairs agree on the inner sites of `Z`,
which contain the sites of the walks. -/
theorem _root_.CoreLean.WilsonLoop.LocalisationWalkConstants.AdmitsBackground.isDefinedAt_ofPair
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ} {W : LocalisationWalkConstants L}
    {c γ : ℝ} (hAdm : W.AdmitsBackground hG c) (hQ : ∀ j, n < j → (oldSeq S n).Ω j = ∅)
    (hQL : S.L = L) (hn : n ≤ S.k) (hR : 27 ≤ S.R)
    (hb : (20 + 2 * (200 * L)) * L * L ^ W.w * L ≤ L ^ S.mM) (hw : W.w ≤ S.mM)
    (hC : RetainedBaseCells (oldSeq S n) W.w)
    {E : ParameterFamilies (retainedBaseReblock (oldSeq S n) W.w hw hC) hG m n κ} (hE : W.IsSupplied γ E)
    (hκ : 0 < κ) {Z : Set (Site (SequenceAverages.N0 S))}
    (hZ : IsWalkSupport (oldSeq S n) n W.w (200 * L + 1) E.ΩD Z) {U U' : Config N (SequenceAverages.N0 S)}
    {α : ℝ} (hU : LatticeKappa.IsGField G U) (hα : 0 ≤ α) (hαc : α ≤ c)
    (hαγ : (L : ℝ) ^ 3 * α < γ) (hUb : RetainedBaseFieldBounds (S := oldSeq S n) hG Z U α)
    (hU' : ∀ μ x, U' μ x ∈ G.complexified)
    (hUU' : ∀ μ x, x ∈ Z → x + unit _ μ ∈ Z → U' μ x = U μ x)
    {Yc : Set (Tor (ellT S.L S.mT))} {σ : Finset (Tor (ellT S.L S.mT))}
    (hσ : (σ : Set (Tor (ellT S.L S.mT))) ⊆
      WalkFamilies.paramCubes (S := retainedBaseReblock (oldSeq S n) W.w hw hC) m n Yc) :
    let V := retainedBaseGaugeExtension (S := oldSeq S n) Z U
    let pair (X : Config N (SequenceAverages.N0 S)) : Quad (retainedBaseReblock (oldSeq S n) W.w hw hC) N :=
      Quad.ofPair X (current (aC (oldSeq S n)) hG X)
    E.IsDefinedAt Yc σ (fun _ ↦ 1) (pair U') ∧ E.IsDefinedAt Yc σ (fun _ ↦ 1) (pair V) ∧
      E.ExpandsAt (pair V) ∧ (pair U').EqOn (pair V) (innerSites (oldSeq S n) Z) ∧
        IsWalkSupport S n W.w E.RW E.ΩD (innerSites (oldSeq S n) Z) := by
  intro V pair
  have hVb : RetainedBaseFieldBounds (S := oldSeq S n) hG Z V α :=
    retained_base_gauge_extension_bounds (oldSeq S n) hG Z U hUb
  have hVG : LatticeKappa.IsGField G V := fun μ x ↦ by
    change retainedBaseGaugeExtension (S := oldSeq S n) Z U μ x ∈ _
    unfold retainedBaseGaugeExtension
    split
    · exact hU μ x
    · exact one_mem _
  have hZin : IsWalkSupport (oldSeq S n) n W.w (200 * L) E.ΩD (innerSites (oldSeq S n) Z) := hZ.innerSites
  have hZ200 : IsWalkSupport (oldSeq S n) n W.w (200 * L) E.ΩD Z :=
    ⟨fun x v hv hd ↦ innerSites_subset (hZin.near_domain x v hv hd),
      fun j hj hjn x v hv hd ↦ innerSites_subset (hZin.near_layer j hj hjn x v hv hd)⟩
  obtain ⟨hcfg, hadm⟩ := hAdm.of_forall_eq_empty hQ hQL hn hR hb hw hC E.hM E.hR E.hD E.isWide
    hZ200 hα hαc hVG hVb hαγ
  have hadmV : WalkFamilies.Admissible E.hD E.RW
      (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) Set.univ (pair V) := by
    rw [hE.RW_eq, hE.RX_eq, hE.β_eq, hE.ccube_eq, hE.cE_eq, hE.γ_eq]
    exact hadm
  have hUV : (pair U').EqOn (pair V) (innerSites (oldSeq S n) Z) := by
    have hU'V : V = retainedBaseGaugeExtension (S := oldSeq S n) Z U' := by
      funext μ x
      by_cases hx : x ∈ Z ∧ x + unit _ μ ∈ Z
      · exact (ite_eq_left hx).trans ((hUU' μ x hx.1 hx.2).symm.trans (ite_eq_left hx).symm)
      · exact (ite_eq_right hx).trans (ite_eq_right hx).symm
    rw [hU'V]
    exact eqOn_ofPair_retainedBaseGaugeExtension (S := oldSeq S n) Z U'
  have hZin' : IsWalkSupport S n W.w E.RW E.ΩD (innerSites (oldSeq S n) Z) := by
    rw [hE.RW_eq]
    exact ⟨hZin.near_domain, fun j hj hjn x v hv hd ↦ hZin.near_layer j hj hjn x v
      (by rw [oldSeq_Ω_le S hjn]; exact hv) hd⟩
  have hadmU : WalkFamilies.Admissible E.hD E.RW
      (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) Set.univ (pair U') :=
    admissible_QXT_eqOn_cubes G E.ccube E.cE E.RX E.γ E.β hadmV hUV
      fun q r hq hr _ ↦ hZin'.enl_subset hq hr
  have hdef {X : Config N (SequenceAverages.N0 S)} (hX : ∀ μ x, X μ x ∈ G.complexified)
      (ha : WalkFamilies.Admissible E.hD E.RW
        (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β) Set.univ (pair X)) :
      E.IsDefinedAt Yc σ (fun _ ↦ 1) (pair X) :=
    { cells := hσ
      norm_lt := fun _ _ ↦ by rw [norm_one]; exact Real.one_lt_exp_iff.2 hκ
      lie := ⟨fun _ _ ↦ (G.lieCSubmodule hG).zero_mem,
        fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem, fun _ ↦ (G.lieCSubmodule hG).zero_mem,
        current_mem _ hG hX⟩
      skew := fun _ _ _ ↦ neg_zero.symm
      adm := ha.mono (Set.subset_univ _) }
  exact ⟨hdef hU' hadmU,
    hdef (fun μ x ↦ AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
      (hVG μ x)) hadmV,
    hE.expandsAt _ hadmV (Quad.conj_ofPair hVG fun μ x ↦ current_mem_lie hG _ hVG μ x) hcfg (fun _ _ _ ↦ neg_zero.symm)
      (fun _ ↦ (G.lieCSubmodule hG).zero_mem), hUV, hZin'⟩

/-! ### The numbers -/

/-- **The field at the parameters one is the background field of the support, for small constants**
(Core, `def:chain-fields` at the parameters `(1, …, 1)`, `prop:parameter-field`, `thm:critical`,
`thm:support`, `lem:nested-dirichlet`).  For a block size of the walks above a cutoff `w₀`, and given
`κ`, `γ` and the number `B₆` of `thm:background-field`, there is `c > 0` with the following property.

Let `Q` be a sequence with `Ω_j = ∅` for `j > n` and a large block size, and let the families have
the Dirichlet domain `Ω_D ⊆ W`, and let `W' ⊇ W` contain the neighbourhoods of the walk cubes (`W'`
may be the support `W`).  Let `U` be a gauge field which is regular on `W'` with a constant `α ≤ c`, `V₀` its data
on the bonds of the layers in `W`, and `φ` the background field of `W` at `(V₀, U)` on the polydisc
`‖B‖_∞ ≤ ρ`, `ρ ≤ c`.  Then for every complex row `B` of the polydisc which vanishes off the bonds of
the layers in `Ω_D`, the field at the pair `(U', J(U'))`, with all parameters equal to one and the data
`𝖻(e^{iB}V₀, V₀)` on these bonds and `0` elsewhere, is `φ(B)`.  Here `U'` is any configuration with
values in `Gᶜ` which is `U` on the bonds of `W'`.

Nothing else is asked of `U` or `U'` off `W'`: the field reads them on `W'` only, and the proof replaces
them by the continuation by `1`. -/
theorem exists_field_one_eq_landauFamily [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hG : G.LieInput) (R₀ : SeqDom) (hL : 28 ≤ R₀.L) :
    ∃ w₀ : ℕ, ∀ W : LocalisationWalkConstants R₀.L, w₀ ≤ W.w → ∀ {κ γ B₆ : ℝ}, 0 < κ → 0 < γ →
    0 ≤ B₆ → ∃ c > 0, ∀ {Q : SeqDom} {n m : ℕ} (_ : ∀ j, n < j → Q.Ω j = ∅), Q.L = R₀.L → n ≤ Q.k →
    27 ≤ Q.R → (20 + 2 * (200 * R₀.L)) * R₀.L * R₀.L ^ W.w * R₀.L ≤ R₀.L ^ Q.mM →
    ∀ (hw : W.w ≤ Q.mM) (hC : RetainedBaseCells Q W.w)
      {E : ParameterFamilies (retainedBaseReblock Q W.w hw hC) hG m n κ}, W.IsSupplied γ E →
    ∀ {Ws Wp : Set (Tor (ellT Q.L Q.mT))}, E.ΩD ⊆ Ws → Ws ⊆ Wp →
      IsWalkSupport Q n W.w (200 * R₀.L + 1) E.ΩD (Q.ef ⁻¹' Wp) →
    ∀ {U : Config N (SequenceAverages.N0 Q)} {α : ℝ}, LatticeKappa.IsGField G U → 0 ≤ α → α ≤ c →
      RetainedBaseFieldBounds (S := Q) hG (Q.ef ⁻¹' Wp) U α →
    ∀ {V₀ : LBond Q → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {φ : (LBond Q → Mat) → Form1 N (SequenceAverages.N0 Q)} {ρ : ℝ}, 0 ≤ ρ → ρ ≤ c →
      (∀ c ∈ retainedLayerBonds Q Ws, V₀ c = layerData Q U c) →
      IsLandauFamilyOn Q hG Ws V₀ U ρ B₆ φ →
    ∀ {U' : Config N (SequenceAverages.N0 Q)}, (∀ μ x, U' μ x ∈ G.complexified) →
      (∀ μ x, x ∈ Q.ef ⁻¹' Wp → x + unit _ μ ∈ Q.ef ⁻¹' Wp → U' μ x = U μ x) →
    ∀ {Yc : Set (Tor (ellT Q.L Q.mT))} {σ : Finset (Tor (ellT Q.L Q.mT))},
      (σ : Set (Tor (ellT Q.L Q.mT))) =
        WalkFamilies.paramCubes (S := retainedBaseReblock Q W.w hw hC) m n Yc →
    ∀ {B : LBond Q → Mat}, B ∈ rowPolydiscC G (LBond Q) ρ →
      (∀ c ∉ retainedLayerBonds Q E.ΩD, B c = 0) →
    ∀ {𝔟 : LBond Q → Mat},
      (∀ c ∈ retainedLayerBonds Q E.ΩD, 𝔟 c = retainedBackgroundConstraint V₀ B c) →
      (∀ c ∉ retainedLayerBonds Q E.ΩD, 𝔟 c = 0) →
      E.field Yc σ (fun _ ↦ 1) (Quad.ofPair U' (current (aC Q) hG U')) 𝔟 = φ B := by
  have hGc := G.isClosed_mats
  have hconn := G.isConnected_carrier
  have hL3 : 3 ≤ R₀.L := by omega
  obtain ⟨P, m₁, R₁, -, -, -, -, -, -, -, -, -, -, hm₂, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨ϱ, c₀, Cpf, a₄, B_H, C₆, a₅, B₅, hc₀, hCpf, ha₄, hBH, -, ha₅, -, hChart⟩, -⟩ :=
    retained_critical_supported_uniform_with_chart_facts R₀ hG hGc hconn 0
  obtain ⟨c₁, hc₁, hRs⟩ := BlockFormDirichlet.exists_RsD_eq_of_fieldBounds (N := N) hG hGc hconn hL3
  obtain ⟨c₂, hc₂, hRs'⟩ := BlockFormDirichlet.exists_RsD_eq_of_fieldBounds_of_units (N := N) hG hGc hconn hL3
  obtain ⟨c₃, r₀, Ccf, hc₃, hr₀, hCcf, hCons⟩ := exists_backgroundConstraint_onGrid G hGc hL3
  obtain ⟨w₁, hw₁⟩ := exists_admitsBackground hG R₀ hL
  have hL0 : 0 < R₀.L := by omega
  have hLr : (0 : ℝ) < R₀.L := by exact_mod_cast hL0
  refine ⟨max w₁ ((24 + 5 * R₁) * R₀.L ^ m₁ + ⌈ϱ⌉₊), fun W hW κ γ B₆ hκ hγ hB₆ ↦ ?_⟩
  obtain ⟨c₄, hc₄, hAdm⟩ := hw₁ W ((le_max_left _ _).trans hW)
  have hpow : (24 + 5 * R₁) * R₀.L ^ m₁ + ⌈ϱ⌉₊ ≤ R₀.L ^ W.w :=
    ((le_max_right _ _).trans hW).trans (Nat.lt_pow_self (by omega)).le
  -- every condition on `α` and `ρ` is a bound by a positive number
  obtain ⟨c, hc, hsmall⟩ : ∃ c > (0 : ℝ), ∀ α ρ : ℝ, 0 ≤ α → α ≤ c → 0 ≤ ρ → ρ ≤ c →
      (α ≤ c₀ ∧ α ≤ c₄ ∧ (R₀.L : ℝ) ^ 3 * α < γ ∧ ((R₀.L : ℝ) ^ m₁ + 1) * (Cpf * α) ≤ a₅ ∧
        (R₀.L : ℝ) ^ 2 * α ≤ c₁ ∧ (R₀.L : ℝ) ^ 2 * α ≤ c₂ ∧ α ≤ c₃) ∧
      ρ < Real.log 2 ∧ ρ < r₀ ∧ B_H * (Ccf * ρ) ≤ a₄ ∧ B₆ * ρ ≤ a₅ ∧
        Real.exp (112 * κ) * (Ccf * ρ) ≤ W.c₁₂ := by
    have hlt {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {b : ℝ} (hb : 0 < b) :
        ∀ᶠ c in 𝓝[>] (0 : ℝ), f c < b :=
      nhdsWithin_le_nhds (hf.continuousAt.eventually_lt continuousAt_const (by rwa [h0]))
    have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), (c < c₀ ∧ c < c₄ ∧ (R₀.L : ℝ) ^ 3 * c < γ ∧
        ((R₀.L : ℝ) ^ m₁ + 1) * (Cpf * c) < a₅ ∧ (R₀.L : ℝ) ^ 2 * c < c₁ ∧
        (R₀.L : ℝ) ^ 2 * c < c₂ ∧ c < c₃) ∧ c < Real.log 2 ∧ c < r₀ ∧ B_H * (Ccf * c) < a₄ ∧
        B₆ * c < a₅ ∧ Real.exp (112 * κ) * (Ccf * c) < W.c₁₂ :=
      ((hlt continuous_id rfl hc₀).and <| (hlt continuous_id rfl hc₄).and <|
        (hlt (by fun_prop) (by simp) hγ).and <| (hlt (by fun_prop) (by simp) ha₅).and <|
        (hlt (by fun_prop) (by simp) hc₁).and <| (hlt (by fun_prop) (by simp) hc₂).and
          (hlt continuous_id rfl hc₃)).and <|
        (hlt continuous_id rfl (Real.log_pos one_lt_two)).and <| (hlt continuous_id rfl hr₀).and <|
        (hlt (by fun_prop) (by simp) ha₄).and <| (hlt (by fun_prop) (by simp) ha₅).and
          (hlt (by fun_prop) (by simp) W.c₁₂_pos)
    obtain ⟨c, ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, h8, h9, h10, h11, h12⟩, hc⟩ :=
      (hev.and self_mem_nhdsWithin).exists
    have hCpf0 : 0 ≤ Cpf := zero_le_one.trans hCpf
    refine ⟨c, hc, fun α ρ hα hαc hρ hρc ↦ ⟨⟨hαc.trans h1.le, hαc.trans h2.le,
      lt_of_le_of_lt ?_ h3, le_trans ?_ h4.le, le_trans ?_ h5.le, le_trans ?_ h6.le,
      hαc.trans h7.le⟩, hρc.trans_lt h8, hρc.trans_lt h9, le_trans ?_ h10.le, le_trans ?_ h11.le,
      le_trans ?_ h12.le⟩⟩ <;> gcongr
  refine ⟨c, hc, ?_⟩
  intro Q n m hQ hQL hn hR27 hb hw hC E hE Ws Wp hΩW hWp hZs U α hU hα hαc hUb V₀ φ ρ hρ hρc hV₀ hφ U' hU'
    hUU' Yc σ hσ B hB hB₀ 𝔟 h𝔟 h𝔟₀
  obtain ⟨⟨hα0, hα4, hαγ, hαp, hα1, hα2, hα3⟩, hρ2, hρr, hρ4, hρ5, hρs⟩ := hsmall α ρ hα hαc hρ hρc
  obtain ⟨S, rfl⟩ : ∃ S, Q = oldSeq S n := ⟨Q, (oldSeq_eq_self hQ).symm⟩
  have hSL : S.L = R₀.L := hQL
  -- the block sizes
  obtain ⟨hm₁w, hmT, hRM, h10, h16, hϱ⟩ := CoreLean.SeqDom.sizes_of_walkBlock_le (S := S) hSL hL hR27 hw hpow hb
  have hm₁ : m₁ ≤ S.mM := hm₁w.trans hw
  let Q₁ := oldSeq (reblockOf S m₁ hm₁) n
  have hRM₁e : Q₁.R * Q₁.L ^ Q₁.mM = S.R * S.L ^ S.mM := by
    change S.R * S.L ^ (S.mM - m₁) * S.L ^ m₁ = _
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm₁]
  have hRM₁ : 2 * Q₁.L ≤ Q₁.R * Q₁.L ^ Q₁.mM := by
    rw [hRM₁e]
    exact hRM
  rw [← hRM₁e] at hϱ
  -- the domains
  have hwide : Q₁.IsWide E.ΩD := E.isWide
  have hmargin := retained_nested_wide_margin (S := Q₁) E.ΩD hwide
  have hcollar : SupportCollar Q₁ (Q₁.ef ⁻¹' E.ΩD) := fun x y hy hx ↦ hmargin y hy _ hx
  have hcollarW : SupportCollar Q₁ (Q₁.ef ⁻¹' Ws) := fun x y hy hx ↦ hΩW (hmargin y hy _ hx)
  obtain ⟨Z, hZ⟩ : ∃ Z : Set (Site (SequenceAverages.N0 S)), Z = (oldSeq S n).ef ⁻¹' Wp := ⟨_, rfl⟩
  rw [← hZ] at hZs hUb
  have hWZ : Q₁.ef ⁻¹' Ws ⊆ Z := fun x hx ↦ hZ ▸ hWp hx
  have hUbW : RetainedBaseFieldBounds (S := Q₁) hG (Q₁.ef ⁻¹' Ws) U α :=
    RetainedSmallField.retainedBaseFieldBounds_subset hWZ hUb
  have hcollarZ : SupportCollar Q₁ Z := fun x y hy hx ↦ hWZ (hcollarW x y hy hx)
  have hZs' : IsWalkSupport S n W.w (200 * R₀.L + 1) E.ΩD Z :=
    ⟨hZs.near_domain, fun j hj hjn x v hv hd ↦ hZs.near_layer j hj hjn x v
      (by rw [oldSeq_Ω_le S hjn]; exact hv) hd⟩
  have hN : RetainedBaseNeighbourhood Q₁ m₁ R₁ E.ΩD Z := hZs'.neighbourhood (by
    rw [hSL]
    exact (Nat.le_add_right _ _).trans hpow)
  -- the continuation by `1`
  obtain ⟨V, hVe⟩ : ∃ V : Config N (SequenceAverages.N0 S),
    V = retainedBaseGaugeExtension (S := Q₁) Z U := ⟨_, rfl⟩
  have hVb : RetainedBaseFieldBounds (S := Q₁) hG Z V α :=
    hVe ▸ retained_base_gauge_extension_bounds Q₁ hG Z U hUb
  have hVG : LatticeKappa.IsGField G V := fun μ x ↦ by
    rw [hVe]
    unfold retainedBaseGaugeExtension
    split
    · exact hU μ x
    · exact one_mem _
  have hUV (μ : Fin 4) (x) (hx : x ∈ Z) (hx' : x + unit _ μ ∈ Z) : V μ x = U μ x := by
    rw [hVe]
    exact ite_eq_left ⟨hx, hx'⟩
  -- the background is admissible, for `V` and for `U'`
  obtain ⟨hdefU, hdefV, hexV, hUVin, hZin'⟩ := hAdm.isDefinedAt_ofPair hQ hQL hn hR27 hb hw hC
    hE hκ hZs hU hα hα4 hαγ hUb hU' (fun μ x hx hx' ↦ hUU' μ x (hZ ▸ hx) (hZ ▸ hx')) hσ.le
  have hVe' : V = retainedBaseGaugeExtension (S := oldSeq S n) Z U := hVe
  rw [← hVe'] at hdefV hexV hUVin
  -- the chart at `V`
  have hgrid {ΩD' : Set (Tor (ellT S.L S.mT))}
      (hD : GridDirichlet (retainedBaseReblock (oldSeq S n) W.w hw hC) E.hM E.hR ΩD') :
      ∃ C : Set (Tor (ellT Q₁.L Q₁.mT)), C ⊆ Lat (ellT Q₁.L Q₁.mT) (sM Q₁ 0) ∧
        ΩD' = ⋃ x ∈ C, cell (sM Q₁ 0) x :=
    gridDirichlet_cells (retainedBaseReblock (oldSeq S n) W.w hw hC) hm₁w hD
  obtain ⟨d, hd⟩ : ∃ d : RetainedCriticalSolutionData (S := Q₁) hG V (Cpf * α) a₄ B_H C₆ E.ΩD,
      RetainedCriticalSupportedFacts d a₅ B₅ := by
    rw [hVe]
    exact (hChart Q₁ hSL rfl hϱ h16 (hSL ▸ h10) E.ΩD hwide hcollar (hgrid E.hD) Z hN U α hα hα0
      (fun i x _ ↦ hU i x) hUb hαp).1
  -- the background field at zero is the background: `U` is critical on the support
  have hφ₁ : IsLandauFamilyOn Q₁ hG Ws V₀ U ρ B₆ φ :=
    (isLandauFamilyOn_retainedBaseReblock_iff (S := oldSeq S n) hm₁
      (retained_base_cells hm₁)).2 hφ
  have hcritW : SupportedCriticalField Q₁ hG (Q₁.ef ⁻¹' Ws) (restrictSupport Q₁ (Q₁.ef ⁻¹' Ws) U) := by
    have h := (hφ₁.real 0 (zero_mem_rowPolydisc hρ)).supportedCriticalField
    have e : AverageHolo.moveC U (aC Q₁ • φ 0) = U :=
      (congrArg (fun A ↦ AverageHolo.moveC U (aC Q₁ • A)) (hφ₁.map_zero hρ)).trans
        ((congrArg (AverageHolo.moveC U) (smul_zero _)).trans (AverageHolo.moveC_zero U))
    exact (congrArg (fun U' ↦ SupportedCriticalField Q₁ hG (Q₁.ef ⁻¹' Ws)
      (restrictSupport Q₁ (Q₁.ef ⁻¹' Ws) U')) e).mp h
  have hcritU : CriticalField Q₁ hG U :=
    (retained_support_critical_iff Q₁ hG _ hcollarW hRM₁ U).2 hcritW
  have hZD : Q₁.ef ⁻¹' E.ΩD ⊆ Z := fun x hx ↦ hWZ (hΩW hx)
  have hcritV : SupportedCriticalField Q₁ hG (Q₁.ef ⁻¹' E.ΩD)
      (restrictSupport Q₁ (Q₁.ef ⁻¹' E.ΩD) V) :=
    (retained_support_critical_iff Q₁ hG _ hcollar hRM₁ V).1
      (RetainedSmallField.criticalField_congr hcollar hRM₁ hcritU fun μ x hx ↦ hUV μ x (hZD hx.1) (hZD hx.2))
  -- the projections of the two domains
  have hRR : RsD Q₁ hG (fun _ ↦ True) (fun W : Matˣ ↦ LogM (W : Mat)) U 1
        (Q₁.ef ⁻¹' E.ΩD) =
      RsD Q₁ hG (fun _ ↦ True) (fun W : Matˣ ↦ LogM (W : Mat)) U 1 (Q₁.ef ⁻¹' Ws) := by
    by_cases hu : Q₁.ef ⁻¹' Ws = Set.univ
    · have hZu : Z = Set.univ := Set.univ_subset_iff.1 (hu ▸ hWZ)
      have hext : retainedBaseGaugeExtension (S := Q₁) Set.univ U = U := by
        funext μ x
        exact ite_eq_left ⟨Set.mem_univ _, Set.mem_univ _⟩
      have hVU : V = U := by rw [hVe, hZu]; exact hext
      have hu1 := hd.algebra.units
      rw [hVU] at hu1
      have hUb' : RetainedBaseFieldBounds (S := Q₁) hG Set.univ U α := hZu ▸ hUb
      obtain ⟨⟨d', hd'⟩, -⟩ := hChart Q₁ hSL rfl hϱ h16 (hSL ▸ h10) Set.univ (Or.inl rfl)
        (fun _ _ _ _ ↦ Set.mem_univ _) (hgrid (Or.inl rfl)) Set.univ (fun _ _ _ _ _ _ _ _ ↦ Set.mem_univ _)
        U α hα hα0 (fun i x _ ↦ hU i x) hUb' hαp
      have hu2 := (congrArg (RetainedPropagatorInvertible (S := Q₁) hG Set.univ) hext).mp
        hd'.algebra.units
      have h := hRs' Q₁ hSL hm₂ hRM₁ E.ΩD Set.univ (Set.subset_univ _) hwide U hU α hα hα2 hUb'
        hu1.1 hu1.2.1 hu2.1 hu2.2.1
      rw [hu]
      exact h
    · exact hRs Q₁ hSL hm₂ hRM₁ E.ΩD Ws hΩW hwide (fun h ↦ (hu h).elim) U hU α hα hα1 hUbW
  -- the constraint at the data of `V`
  obtain ⟨hC1, hC2, -⟩ := hCons Q₁ hSL hm₂ hRM₁ E.ΩD hwide hcollar hG m₁ R₁ Z hN U α hα hα3 hUb V
    hVe hVG (retained_support_nearby_chart_row_plaquettes hG Q₁ Z hcollarZ hRM₁ V α hVb)
  have hbW {c : LBond Q₁} (hc : c ∈ retainedLayerBonds Q₁ E.ΩD) : c ∈ retainedLayerBonds Q₁ Ws :=
    ⟨hΩW hc.1, hΩW hc.2⟩
  have hV₀V : ∀ c ∈ retainedLayerBonds Q₁ E.ΩD, V₀ c = layerData Q₁ V c := fun c hc ↦ by
    rw [hVe, layerData_retainedBaseGaugeExtension hN hcollar hRM₁ U hc]
    exact hV₀ c (hbW hc)
  refine field_one_eq_landauFamily (S := S) (hmw := hw) (hC := hC) (hm₁ := hm₁) hκ hmT
    (hE.γ_eq ▸ hγ.le) hσ hdefU hdefV hZin' hUVin hexV hd ha₄ hBH.le hcritV hφ₁ hΩW
    hm₂ hRM₁ hRR (fun i x hx ↦ ?_) hV₀V hC1 (fun B hB ↦ hC2 B hB.le) hCcf.le hB₆ hρ2 hρr hρ4 hρ5
    (hE.c₁₂_eq ▸ hρs) hB hB₀ fun c _ ↦ ?_
  · rw [hVe, retainedBaseGaugeExtension_eq_of_mem_nearD hN U i hx]
  · by_cases hc : c ∈ retainedLayerBonds Q₁ E.ΩD
    · have hread {b : LBond Q₁} (hb : criticalRegularConstraintUses Q₁ c b) :
          V₀ b = layerData Q₁ V b :=
        hV₀V b (retained_support_constraint_reads_inside (S := Q₁) E.ΩD hwide hRM₁ c b hc hb)
      refine (h𝔟 c hc).trans (retained_principal_constraint_local (S := Q₁) _ _ _ _ c
        (fun b hb ↦ ?_) fun b hb ↦ hread hb)
      exact congrArg (expU (Complex.I • B b) * ·) (hread hb)
    · -- off the domain the bond is of the scale `0` and the row vanishes there
      have hs := scale_eq_zero_of_notMem_retainedLayerBonds hwide hRM₁ hc
      rw [h𝔟₀ c hc, hC1.2.2 B 0 c, hC1.1]
      · rfl
      · rintro b (rfl | ⟨k, hk, -⟩)
        · exact hB₀ b hc
        · rw [hs] at hk
          exact absurd hk (Nat.succ_ne_zero k).symm

end CoreLean.WilsonLoop.ParameterFamilies

end
