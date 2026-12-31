module

public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.ChainLiftSource
public import CoreLean.WilsonLoop.Core.ChainSecondConfig
public import CoreLean.WilsonLoop.Core.ChainSecondCentre

/-!
# Decay of the sources of the operation

Core, `lem:kept-anchors`(i), `eq:sources-far`. Use the distance of the new
sequence for all the links. A source on bonds is measured at the first
end, even if the second end is the one in a box.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {N : ℕ} {G : GaugeGroup N}

namespace LocalisedSetting

variable {S : Scales} {e e' e₁ e₂ e₃ R R' R₁ R₂ R₃ : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} {he₁ : e₁ ≤ S.mT} {he₂ : e₂ ≤ S.mT} {he₃ : e₃ ≤ S.mT}
  [NeZero R'] [NeZero R₁]
  {𝔖 : LocalisedSetting he R he' R'} {𝔗 : LocalisedSetting he₂ R₂ he₃ R₃}
  {D : DomainSeq S e₁ he₁ R₁} {x : Site S.size} {T : Finset (Site S.size)}
  {δ η d : ℝ}

/-- The weight of an end in the treated set for any of the three
localised sequences. -/
theorem plainSite_decay (hD : ∀ i, 𝔖.D'.Ω i ⊆ D.Ω i) (hη : 0 ≤ η) (hδ : η ≤ δ)
    (hd : ∀ v ∈ T, d ≤ D.siteDist x v) {y : Site S.size} (hy : y ∈ T) :
    Real.exp (-δ * 𝔖.D'.siteDist x y) ≤ Real.exp (-(η * d)) := by
  rw [neg_mul]
  exact Real.exp_le_exp.2 (neg_le_neg ((mul_le_mul_of_nonneg_left (hd y hy) hη).trans
    (mul_le_mul hδ (DomainSeq.siteDist_le_of_Ω_subset hD x y) (D.siteDist_nonneg x y)
      (hη.trans hδ))))

/-- The outer source of a link from the decay of its parameter field.
Only the units on the boundary strip have to agree with those of the
walk sequence. -/
theorem UnitDecaysFrom.plainSource_decay {U : Config N S.size} {H : Form1 N S.size}
    {B V : Finset (Site S.size)} {β ε K : ℝ}
    (h : 𝔗.UnitDecaysFrom D V T β ε K U H) (hK : 0 ≤ K)
    (hsub : B ⊆ V) (hu : ∀ z ∈ B, 𝔖.D.spacingAt z = 𝔗.D.spacingAt z)
    (hD : ∀ i, 𝔖.D'.Ω i ⊆ D.Ω i) (hη : 0 ≤ η) (hδ : η ≤ δ) (hε : η ≤ ε)
    (hd : ∀ v ∈ T, d ≤ D.siteDist x v) :
    𝔖.unitNormOn B δ U H x ≤ K * Real.exp (-(η * d)) := by
  refine (unitNormOn_le_iff (by positivity)).2 fun y hy ↦ ?_
  rw [hu y hy]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right unitHolder_nonneg)
    (Real.exp_nonneg _)).trans (h.exp_mul_le hK hη hε hδ hD (hsub hy) hd)

/-- The data term of `eq:chain-sources`, using the support of the
exponent and the uniform bound on its values. -/
theorem plainData_decay {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S} {K : ℝ}
    (hD : ∀ i, 𝔖.D'.Ω i ⊆ D.Ω i) (hη : 0 ≤ η) (hδ : η ≤ δ) (hK : 0 ≤ K)
    (hE : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      E i b.1 b.2 ≠ 0 → (S.cells i hi).centre b.2 ∈ T ∧ ‖E i b.1 b.2‖ ≤ K)
    (hd : ∀ v ∈ T, d ≤ D.siteDist x v) :
    𝔖.dataNorm δ E x ≤ K * Real.exp (-(η * d)) := by
  refine (dataNorm_le_iff (by positivity)).2 fun i hi b hb hbY ↦ ?_
  by_cases hz : E i b.1 b.2 = 0
  · rw [hz, norm_zero, mul_zero]; positivity
  obtain ⟨hmem, hle⟩ := hE i hi b hb hbY hz
  rw [mul_comm]
  exact mul_le_mul hle (plainSite_decay hD hη hδ hd hmem) (Real.exp_nonneg _) hK

/-- Passage from a pointwise source to the weighted supremum of the
next link. The incoming term is measured with the first link's distance,
the decaying term with the distance of the new sequence. -/
theorem plainSource_transfer [NeZero R₃] {U V : Config N S.size}
    {A F : Form1 N S.size} {K B : ℝ}
    (hD : ∀ i, 𝔖.D'.Ω i ⊆ D.Ω i) (hsub : ∀ i, 𝔖.D'.Ω i ⊆ 𝔗.D'.Ω i)
    (hη : 0 ≤ η) (hδ : η ≤ δ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hd : ∀ v ∈ T, d ≤ D.siteDist x v)
    (hf : ∀ y ∈ 𝔖.plusSites, ∀ l : ℝ, (∀ v ∈ T, l ≤ D.siteDist y v) →
      unitNorm V F (𝔖.D.spacingAt y) y ≤
        K * 𝔗.weightedUnitNorm δ U A y + B * Real.exp (-(η * l))) :
    𝔖.weightedUnitNorm δ V F x ≤
      K * 𝔗.weightedUnitNorm δ U A x + B * Real.exp (-(η * d)) := by
  have ht := hη.trans hδ
  have hn : 0 ≤ 𝔗.weightedUnitNorm δ U A x := weightedUnitNorm_nonneg
  refine (weightedUnitNorm_le_iff (by positivity)).2 fun y hy ↦ ?_
  have hl : ∀ v ∈ T, d - D.siteDist x y ≤ D.siteDist y v :=
    fun v hv ↦ by linarith only [hd v hv, D.siteDist_triangle x y v]
  refine (mul_le_mul_of_nonneg_left (hf y hy _ hl) (Real.exp_nonneg _)).trans ?_
  rw [mul_add, mul_left_comm _ K, mul_left_comm _ B, ← Real.exp_add]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hK)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB)
  · have h := 𝔗.exp_mul_unitNormOn_le ht (T := 𝔗.plusSites) (U := U) (c := A) x y
    refine le_trans ?_ h
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonpos_left (DomainSeq.siteDist_le_of_Ω_subset hsub _ _) (neg_nonpos.2 ht)))
      weightedUnitNorm_nonneg
  · linarith only [mul_le_mul hδ (DomainSeq.siteDist_le_of_Ω_subset hD x y)
      (D.siteDist_nonneg x y) ht]

/-- At a site of the one-site enlargement, the smallness of the link
on its domain controls both incoming fields. This includes the first
layer of sites inside a hole. -/
theorem IsLinkArgument.plainLink_patch [NeZero R] [NeZero N]
    {n : ℕ} {Y₀ : Finset (Site S.size)} {hG : G.LieInput} {ν : FlowNumbers}
    {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {τ₀ s : ℝ} {J : LinkArgument N S}
    (h : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s J)
    (hRM : 2 * S.L ≤ R' * S.L ^ e') (hδ : 0 ≤ ν.rate) (hx : x ∈ 𝔖.plusSites) :
    unitNorm (U.extend 1).toConfig J.fluctuation (𝔖.D.spacingAt x) x +
      unitNorm (U.extend 1).toConfig J.inner (𝔖.D.spacingAt x) x ≤
      Real.exp (ν.rate * (4 * S.L)) * s := by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.mp hx).2
  obtain ⟨s₁, s₂, hle, hs, hs₂, -⟩ := h.exists_le
  have hdist : 𝔖.D'.siteDist y x ≤ 4 * S.L := by
    simpa using 𝔖.D'.siteDist_le_of_dinf_le (c := 1) hRM
      ((dinf_comm y x).trans_le (hxy.trans (by rw [one_mul]; exact Nat.one_le_pow _ _ S.L_pos)))
  have hwt := add_le_add (le_weightedUnitNorm (δ := ν.rate) (x := y)
    (U := (U.extend 1).toConfig) (c := J.fluctuation) hx)
    (le_weightedUnitNorm (δ := ν.rate) (x := y) (U := (U.extend 1).toConfig) (c := J.inner) hx)
  rw [← mul_add] at hwt
  have hh := hwt.trans ((le_add_of_nonneg_right unitNormOn_nonneg).trans (hs y hy))
  rw [← inv_mul_le_iff₀ (Real.exp_pos _), ← Real.exp_neg]
  refine le_trans ?_ (hh.trans (by linarith only [hle, hs₂]))
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
    (by linarith only [mul_le_mul_of_nonneg_left hdist hδ]))
    (add_nonneg (unitNorm_nonneg (𝔖.D.spacingAt_pos _).le)
      (unitNorm_nonneg (𝔖.D.spacingAt_pos _).le))

/-- The remaining sources of the third link in `eq:third-configuration`.
The inner field and exponent are supported in the components, as in
`prop:third-configuration`(i),(ii). The bound for the field in a hole
is supplied by smallness of the argument, independently of the chosen
continuation of the preceding frame. -/
theorem IsLinkArgument.plainThird_source [NeZero R] [NeZero N]
    {n : ℕ} {Y₀ : Finset (Site S.size)} {hG : G.LieInput} {ν : FlowNumbers}
    {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {τ₀ s : ℝ} {J : LinkArgument N S}
    (h : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s J)
    (hRM : 2 * S.L ≤ R' * S.L ^ e') (hs : 0 ≤ s)
    (hD : ∀ i, 𝔖.D'.Ω i ⊆ D.Ω i) (hη : 0 ≤ η) (hδ : η ≤ ν.rate)
    (hd : ∀ v ∈ T, d ≤ D.siteDist x v) (hx : x ∈ 𝔖.Y)
    (hi : ∀ y ∈ 𝔖.plusSites, y ∉ T → ∀ μ z, dinf y z ≤ 1 → J.inner μ z = 0)
    (he : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      (S.cells i hi).centre b.2 ∉ T → J.exponent i b.1 b.2 = 0)
    {β ε K Cl : ℝ} {V : Finset (Site S.size)}
    (houter : 𝔗.UnitDecaysFrom D V T β ε K (U.extend 1).toConfig J.outer)
    (hsub : 𝔖.boundarySites n Y₀ ⊆ V)
    (hu : ∀ z ∈ 𝔖.boundarySites n Y₀, 𝔖.D.spacingAt z = 𝔗.D.spacingAt z)
    (hK : 0 ≤ K) (hCl : 0 ≤ Cl) (hε : η ≤ ε) :
    𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner x +
      Cl * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x +
      𝔖.dataNorm ν.rate J.exponent x ≤
      (Real.exp (ν.rate * (4 * S.L)) * s + Cl * K + s) * Real.exp (-(η * d)) := by
  have h₁ := houter.plainSource_decay hK hsub hu hD hη hδ hε hd
  rw [add_mul, add_mul, mul_assoc Cl]
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left h₁ hCl))
    (plainData_decay hD hη hδ hs ?_ hd)
  · refine (weightedUnitNorm_le_iff (by positivity)).2 fun y hy ↦ ?_
    by_cases hyT : y ∈ T
    · rw [mul_comm]
      exact mul_le_mul ((le_add_of_nonneg_left (unitNorm_nonneg (𝔖.D.spacingAt_pos _).le)).trans
        (h.plainLink_patch hRM (hη.trans hδ) hy)) (plainSite_decay hD hη hδ hd hyT)
        (Real.exp_nonneg _) (by positivity)
    have hz : ∀ μ z, dinf y z ≤ 1 → J.inner μ z = (0 : Form1 N S.size) μ z := hi y hy hyT
    rw [unitNorm_congr_form hz, unitNorm_zero, mul_zero]
    positivity
  · intro i hi b hb hbY hne
    obtain ⟨s₁, s₂, hle, hS, _, hE⟩ := h.exists_le
    have h₀ : 0 ≤ s₁ := (add_nonneg (add_nonneg weightedUnitNorm_nonneg
      weightedUnitNorm_nonneg) unitNormOn_nonneg).trans (hS x hx)
    exact ⟨by_contra fun hn ↦ hne (he i hi b hb hbY hn),
      (hE i hi b hb hbY).trans (by linarith only [h₀, hle])⟩

end LocalisedSetting

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers}
  {Y₃ Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}

local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃)
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL
  (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

/-- A bond meeting a box at either end has its first end in a treated
component, including for the function `E°` of the second link. -/
theorem plainBox_centre (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hin : i ≤ n)
    (hb : b ∈ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳)) :
    (C.cells i hi).centre b.2 ∈ ℓ.treatedRegion 𝒳 := by
  rw [treatedBoxRegion, Scales.bondsMeeting_biUnion] at hb
  obtain ⟨X, hX, hx⟩ := mem_biUnion.1 hb
  have hd := (h𝒳 X hX).distGE_treatedBox_compl.mono
    (Nat.le_mul_of_pos_left _ (by norm_num)) subset_rfl subset_rfl
  exact unionSites_subset_treatedRegion hX (Scales.mem_bondsWithin.1
    (Scales.bondsMeeting_subset_bondsWithin hi (h𝒳 X hX).treatedBox_subset_unionSites hd
      ((Nat.pow_le_pow_right C.L_pos hin).trans (C.pow_le_M_mul_R_mul_pow n)) hx)).1

/-- On inner bonds starting outside the components the first two links
use precisely the same data as the corresponding plain links. -/
theorem plainInnerData (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (A : ℓ.ChainArguments N) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hin : i ≤ n) (hx : (C.cells i hi).centre b.2 ∉ ℓ.treatedRegion 𝒳) :
    ℓ.pairBoxData P.toOperationParams 𝒳 A.boxField A.config i b.1 b.2 =
        C.complexAverages A.config i b.1 b.2 ∧
      ℓ.pairCutData P.toOperationParams 𝒳 A.cutReference A.config i b.1 b.2 =
        C.complexAverages A.config i b.1 b.2 := by
  have hb : b ∉ C.bondsMeeting i hi (ℓ.treatedBoxRegion P.toOperationParams 𝒳) :=
    fun h ↦ hx (h𝒳.plainBox_centre hin h)
  have hb₁ : b ∉ ℓ.chainBoxBonds P.toOperationParams 𝒳 i hi :=
    fun h ↦ hb (mem_chainBoxBonds.1 h).2
  have hb₂ : b ∉ ℓ.chainCutTrivialBonds P.toOperationParams 𝒳 i hi := fun h ↦
    hb (Scales.bondsMeeting_mono h𝒳.chainReducedRegion_subset_treatedBoxRegion
      (mem_chainCutTrivialBonds.1 h).2.1)
  exact ⟨ComplexData.piecewise_apply_of_notMem hi hb₁,
    (ComplexData.piecewise_apply_of_notMem hi hb₁).trans
      (ComplexData.piecewise_apply_of_notMem hi hb₂)⟩

/-- The inner field of the second link vanishes with its first differences
off the components, including the sites next to the support of the field. -/
theorem IsSecondSource.plainInner_decay [NeZero N] [CompactSpace G.carrier]
    {K ς : ℝ} {J : LinkArgument N C.toScales}
    {h h₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K ς J h h₀)
    {δ η d : ℝ} (hη : 0 ≤ η) (hδ : η ≤ δ) (hK : 0 ≤ K) (hς : 0 ≤ ς)
    {x : Site C.size} (hd : ∀ v ∈ ℓ.treatedRegion 𝒳, d ≤ (h𝒳.chainNewSeq hL).siteDist x v) :
    (𝔖₂).weightedUnitNorm δ ((U₂).extend 1).toConfig J.inner x ≤
      K * (C.spacing (P.oldOrder n) / C.spacing n) * ς * Real.exp (-(η * d)) := by
  have h₀' := C.spacing_pos (P.oldOrder n)
  have h₁ := C.spacing_pos n
  refine (LocalisedSetting.weightedUnitNorm_le_iff (by positivity)).2 fun y hy ↦ ?_
  by_cases hmem : y ∈ ℓ.treatedRegion 𝒳
  · have hD (i) : (𝔖₂).D'.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i :=
      ((𝔖₂).Ω_subset i).trans (chainOldΩ_subset_chainNewΩ i)
    rw [mul_comm]
    exact mul_le_mul ((le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans
      (H.inner_le y hy)) (LocalisedSetting.plainSite_decay hD hη hδ hd hmem)
        (Real.exp_nonneg _) (by positivity)
  have hz : ∀ μ z, dinf y z ≤ 1 → J.inner μ z = (0 : Form1 N C.size) μ z := by
    intro μ z hyz
    refine H.inner_eq_zero μ z fun h ↦ hmem
      (h𝒳.siteNbhd_chainNbhd_subset_treatedRegion hL 𝔫.toBoundaryParams.eMc_add_two_le ?_)
    refine siteNbhd_mono subset_rfl ?_
      (siteNbhd_siteNbhd_subset _ _ 1 (mem_siteNbhd.2 ⟨z, h, hyz⟩))
    rw [mul_assoc]
    have : 0 < C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n := by positivity
    omega
  rw [unitNorm_congr_form hz, unitNorm_zero, mul_zero]
  positivity

/-- Decay of the function `E°` of the second configuration, at any rate
up to the one used for the data norm. -/
theorem IsSecondSource.plainData_decay [NeZero N] [CompactSpace G.carrier]
    {K ς : ℝ} {J : LinkArgument N C.toScales}
    {h h₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K ς J h h₀)
    {δ η d : ℝ} (hη : 0 ≤ η) (hδ : η ≤ δ) (hK : 0 ≤ K) (hς : 0 ≤ ς)
    {x : Site C.size} (hd : ∀ v ∈ ℓ.treatedRegion 𝒳, d ≤ (h𝒳.chainNewSeq hL).siteDist x v) :
    (𝔖₂).dataNorm δ J.exponent x ≤ K * C.M * ς * Real.exp (-(η * d)) := by
  have hD (i) : (𝔖₂).D'.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i :=
    ((𝔖₂).Ω_subset i).trans (chainOldΩ_subset_chainNewΩ i)
  refine LocalisedSetting.plainData_decay hD hη hδ (by positivity) ?_ hd
  intro i hi b hb hbY hn
  have hin : i ≤ n := le_of_mem_layerBonds_outerSeqOn (h𝒳 := h𝒳)
    (𝔟 := 𝔫.toBoundaryParams) (hL := hL) hb
  have hmem : b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P.toOperationParams 𝒳) :=
    by_contra fun h ↦ hn (H.exponent_eq_zero i hi b hb hbY (.inr h))
  refine ⟨h𝒳.plainBox_centre hin
    (Scales.bondsMeeting_mono h𝒳.chainReducedRegion_subset_treatedBoxRegion hmem), ?_⟩
  rcases hin.eq_or_lt with rfl | hlt
  · exact H.exponent_le b hb hbY
  have h₁ : C.spacing i / C.spacing n ≤ 1 :=
    (div_le_one (C.spacing_pos _)).2 (C.spacing_monotone hlt.le)
  have hM : (1 : ℝ) ≤ C.M := Nat.one_le_cast.mpr (Nat.one_le_pow _ _ C.L_pos)
  exact (H.exponent_le_of_lt i hi hlt b hb hbY).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₁.trans hM) hK) hς)

open scoped Label

variable {Cfl Cl e K ς η ε β L₃ L₂ d : ℝ} {𝔄 : Form1 N C.size}
  {A : ℓ.ChainArguments N} {x : Site C.size}
  {eW e' R' : ℕ} {he' : e' ≤ C.mT}

/-- The first source bound, with the parameter field estimated on its
walk sequence. No summation over the number of boxes is needed. -/
theorem plainFirstBound {hw : eW ≤ C.eM}
    {𝔗 : LocalisedSetting (hw.trans C.eM_le_mT) (27 * C.L ^ (C.eM - eW)) he' R'}
    (h𝔗 : 𝔗.D = newWalkSeq[h𝒳, hL, hw])
    (hF : 𝔗.UnitDecaysFrom (h𝒳.chainNewSeq hL) ((𝔖₃).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₃))
      (ℓ.treatedRegion 𝒳) β ε L₃ ((U₃).extend 1).toConfig A.form₃)
    (hη : 0 ≤ η) (hδ : η ≤ ν.rate) (hε : η ≤ ε)
    (hL₃ : 0 ≤ L₃) (hC : 0 ≤ Cfl) (hl : 0 ≤ Cl) (he : 0 ≤ e)
    (hd : ∀ v ∈ ℓ.treatedRegion 𝒳, d ≤ (h𝒳.chainNewSeq hL).siteDist x v) :
    h𝒳.firstBound hL 𝔫 ν Y₃ Z Cfl Cl e 𝔄 A.form₃ x ≤
      ν.boundFactor C.L Cfl * ((𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
        (Cl * L₃ + e) * Real.exp (-(η * d))) := by
  have hD (i) : (𝔖₃).D'.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i := (𝔖₃).Ω_subset i
  have hH := hF.plainSource_decay hL₃ subset_rfl (fun y _ ↦ by rw [h𝔗]; rfl)
    hD hη hδ hε hd
  have hbox : (𝔖₃).bondDecay ν.rate ℓ.ord_le
      (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBoxRegion P.toOperationParams 𝒳 ∩ (𝔖₃).Y)) x ≤
      Real.exp (-(η * d)) := by
    refine Real.sSup_le ?_ (Real.exp_nonneg _)
    rintro _ ⟨b, hb, rfl⟩
    exact LocalisedSetting.plainSite_decay hD hη hδ hd
      (h𝒳.plainBox_centre (hi := ℓ.ord_le) (b := b) le_rfl (Scales.bondsMeeting_mono inter_subset_left hb))
  unfold firstBound
  refine mul_le_mul_of_nonneg_left ?_ (FlowNumbers.boundFactor_nonneg hC)
  rw [add_assoc, add_mul, mul_assoc Cl]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hH hl)
    (mul_le_mul_of_nonneg_left hbox he))

/-- The second outer source uses the unit of the cut sequence. It is
the old unit on the boundary strip by `sc_outerWalkSeq`. -/
theorem plainSecondBoundary {hw : eW ≤ 𝔫.toBoundaryParams.eMc}
    {𝔗 : LocalisedSetting (hw.trans (𝔫.toBoundaryParams.eMc_le_eM.trans C.eM_le_mT))
      (27 * C.L ^ (𝔫.toBoundaryParams.eMc - eW)) he' R'}
    {J : LinkArgument N C.toScales}
    (hY : Cubes.IsUnionOfComponents 𝒳 Y₂)
    (h𝔗 : 𝔗.D = outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw])
    (hF : 𝔗.UnitDecaysFrom (h𝒳.chainNewSeq hL)
      ((𝔖₂).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₂))
      (ℓ.treatedRegion 𝒳) β ε L₂ ((U₂).extend 1).toConfig J.outer)
    (hη : 0 ≤ η) (hδ : η ≤ ν.rate) (hε : η ≤ ε) (hL₂ : 0 ≤ L₂)
    (hd : ∀ v ∈ ℓ.treatedRegion 𝒳, d ≤ (h𝒳.chainNewSeq hL).siteDist x v) :
    (𝔖₂).unitNormOn ((𝔖₂).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₂))
      ν.rate ((U₂).extend 1).toConfig J.outer x ≤ L₂ * Real.exp (-(η * d)) := by
  have hD (i) : (𝔖₂).D'.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i :=
    ((𝔖₂).Ω_subset i).trans (chainOldΩ_subset_chainNewΩ i)
  refine hF.plainSource_decay hL₂ subset_rfl ?_ hD hη hδ hε hd
  intro y hy
  obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
  rw [h𝔗, DomainSeq.spacingAt, DomainSeq.spacingAt]
  have hpos : 0 < C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n := by positivity
  exact congrArg C.spacing (sc_outerWalkSeq (h𝒳 := h𝒳) (hL := hL)
    (𝔟 := 𝔫.toBoundaryParams) (hw := hw) hY
    (siteNbhd_mono (inter_subset_left.trans sdiff_subset) (by omega) (mem_inter.mp hy₁).2)
    (siteNbhd_mono subset_rfl (by rw [mul_assoc]; omega) hy₂)).symm

/-- The first two fields of the operation against a single decaying
source, with the constants of `eq:first-configuration` and
`eq:second-configuration`. -/
theorem plainFirstSecond [NeZero N] [CompactSpace G.carrier]
    {Wp : Finset (Site C.size)} {B : FlowBase N C.toScales}
    {y₃ y₂ : Form1 N C.size} {J : LinkArgument N C.toScales}
    {k₃ k₂ h h₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H₃ : h𝒳.IsFirstConfig hL 𝔫 ν Y₃ Z Wp Cfl Cl e B 𝔄 A y₃ k₃)
    (H₂ : h𝒳.IsSecondConfig hL 𝔫 ν Y₃ Y₂ Z Wp Cfl Cl e 𝔄 A J y₂ k₂)
    (H : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K ς J h h₀)
    (hx₃ : x ∈ (𝔖₃).Y) (hx₂ : x ∈ (𝔖₂).Y)
    (hη : 0 ≤ η) (hδ : η ≤ ν.rate) (hK : 0 ≤ K) (hς : 0 ≤ ς)
    (hC : 0 ≤ Cfl) (hl : 0 ≤ Cl)
    (hd : ∀ v ∈ ℓ.treatedRegion 𝒳, d ≤ (h𝒳.chainNewSeq hL).siteDist x v)
    (hf : h𝒳.firstBound hL 𝔫 ν Y₃ Z Cfl Cl e 𝔄 A.form₃ x ≤
      ν.boundFactor C.L Cfl * ((𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
        (Cl * L₃ + e) * Real.exp (-(η * d))))
    (hs : (𝔖₂).unitNormOn ((𝔖₂).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₂))
      ν.rate ((U₂).extend 1).toConfig J.outer x ≤ L₂ * Real.exp (-(η * d))) :
    let t := Real.exp (-(η * d))
    let b := ν.boundFactor C.L Cfl * ((𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
      (Cl * L₃ + e) * t)
    unitNorm ((U₃).extend 1).toConfig y₃ ((𝔖₃).D.spacingAt x) x ≤ b ∧
    unitNorm ((U₂).extend 1).toConfig y₂ ((𝔖₂).D.spacingAt x) x ≤
      2 * Cfl * (b + (K * (C.spacing (P.oldOrder n) / C.spacing n) * ς +
        Cl * L₂ + K * C.M * ς) * t) := by
  intro t b
  refine ⟨(H₃.unitNorm_le_firstBound x (mem_inter.2 ⟨(mem_inter.1 hx₃).1,
      LocalisedSetting.Y_subset_plusSites 𝔖₃ hx₃⟩)).trans hf,
    (H₂.unitNorm_le x hx₂).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  have hsum := add_le_add (add_le_add (add_le_add hf (H.plainInner_decay hη hδ hK hς hd))
    (mul_le_mul_of_nonneg_left hs hl)) (H.plainData_decay hη hδ hK hς hd)
  exact hsum.trans_eq (by unfold b t; ring)

variable {Y₁ : Finset (Site C.size)}
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL Y₁
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)

/-- The third distance dominates that of the first link, also for
a set of sites on the finer grid of `def:chain-pair`. -/
theorem plainThird_subset (hY : Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites Y₃) (i : ℕ) :
    (𝔖₁).D'.Ω i ⊆ (𝔖₃).D'.Ω i := by
  refine DomainSeq.localisedSeq_Ω_mono (hle := le_rfl) (hle' := 𝔫.toBoundaryParams.eMc_le_eM)
    (hR := le_rfl) (hR' := le_rfl) ?_ hY i
  intro j
  exact (cutΩ_subset j).trans
    ((h𝒳.Ω_subset_chainOldΩ j).trans (chainOldΩ_subset_chainNewΩ j))

/-- On the third strip the incoming field is in the units of the
label. Outside the treated components it is bounded by the second
field at a site of `Y_2^+`, which lies in `Y₂ ∖ 𝒲₂`: in the domain of the
second link or, outside `W`, next to it. -/
theorem plainThirdSites
    (hY : siteNbhd Y₁ 1 ⊆ (C.pi n ℓ.ord_le).unionSites Y₂)
    (hx : x ∈ (𝔖₁).plusSites) (hxT : x ∉ ℓ.treatedRegion 𝒳) (F : Form1 N C.size) :
    x ∈ (𝔖₂).plusSites ∧ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2 ∧
      unitNorm ((U₁).extend 1).toConfig F ((𝔖₁).D.spacingAt x) x ≤
      unitNorm ((U₂).extend 1).toConfig F ((𝔖₂).D.spacingAt x) x := by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  have hy₁ : y ∈ Y₁ := (mem_sdiff.1 (mem_inter.1 hy).1).1
  have hx₂ := hY (mem_siteNbhd.2 ⟨y, hy₁, hxy⟩)
  have hnot : x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 2 := fun h ↦ hxT
    (h𝒳.siteNbhd_chainNbhd_subset_treatedRegion hL 𝔫.toBoundaryParams.eMc_add_two_le
      (subset_siteNbhd _ _ h))
  have hyS : y ∈ (𝔖₂).Y := mem_inter.2 ⟨mem_sdiff.2
    ⟨hY (subset_siteNbhd _ 1 hy₁), (mem_sdiff.1 (mem_inter.1 hy).1).2⟩, (mem_inter.1 hy).2⟩
  have h2 : 2 + 2 * C.M ≤ C.M * C.L := by
    have hM : C.M * 28 ≤ C.M * C.L := Nat.mul_le_mul_left C.M hL
    have hM₀ : 0 < C.M := pow_pos C.L_pos _
    omega
  have hsup {z : Site C.size} (hz : dinf z y ≤ 2) : z ∈ ℓ.chainNewSupport 𝒳 :=
    mem_union_left _ (ℓ.mem_supportPlus_of_mem_linkSupport_of_dinf_le (mem_inter.1 hy).2
      ((Nat.add_le_add_right hz _).trans h2))
  have hx' : x ∈ (𝔖₂).plusSites := mem_inter.2 ⟨mem_inter.2 ⟨(C.pi n ℓ.ord_le).subset_enlargeSites 1 _ hx₂,
    hsup (hxy.trans one_le_two)⟩, mem_siteNbhd.2 ⟨y, hyS, hxy⟩⟩
  have hstar (μ) : x + unit _ μ ∈ (𝔖₁).X := by
    refine mem_inter.2 ⟨(C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _
      (mem_siteNbhd.2 ⟨y, hy₁, ?_⟩), hsup ((dinf_triangle (x + unit _ μ) x y).trans
        (Nat.add_le_add (dinf_add_unit x μ) hxy))⟩
    have h₁ := 𝔫.toBoundaryParams.two_mul_le_pi_side hL ℓ.ord_le
    have h₂ : 0 < C.L ^ n := pow_pos C.L_pos _
    have h₃ := (dinf_triangle (x + unit _ μ) x y).trans
      (Nat.add_le_add (dinf_add_unit x μ) hxy)
    omega
  have h₂ := hx'
  rw [unitNorm_congr (SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₁).X Z.base 1)
      (mem_inter.1 hx).1 hstar,
    unitNorm_congr (SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₂).X Z.base 1)
      (mem_inter.1 h₂).1 (add_unit_mem_secondSetting_X h₂)]
  exact ⟨hx', mem_sdiff.2 ⟨hx₂, hnot⟩, unitNorm_mono_unit (DomainSeq.spacingAt_pos _ _).le
    (DomainSeq.spacingAt_le_of_Ω_subset (D' := (𝔖₁).D) (D := (𝔖₂).D) h𝒳.Ω_subset_chainOldΩ x)⟩

/-- The third incoming source. The constant `B` multiplies the decaying
part of the second estimate in `plainFirstSecond`; `K` multiplies the
source of the argument. At sites inside a hole only the smallness
of the input of the third link is used. -/
theorem plainThird_transfer [NeZero N]
    {J : LinkArgument N C.toScales} {Zr : MinimiserCentre G C.toScales} {τ s B : ℝ}
    (H : (𝔖₁).IsLinkArgument n Y₁ 𝔫.cubeTest.hG ν U₁ Zr τ s J)
    (hY : siteNbhd Y₁ 1 ⊆ (C.pi n ℓ.ord_le).unionSites Y₂)
    (hY' : Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites Y₃)
    (hMc : 1 ≤ 𝔫.toBoundaryParams.eMc) (hη : 0 ≤ η) (hδ : η ≤ ν.rate)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hd : ∀ v ∈ ℓ.treatedRegion 𝒳, d ≤ (h𝒳.chainNewSeq hL).siteDist x v)
    (h₂ : ∀ y ∈ (𝔖₂).plusSites,
      y ∈ (C.pi n ℓ.ord_le).unionSites Y₂ \ ℓ.chainNbhd P.toOperationParams 𝒳 2 → ∀ l : ℝ,
      (∀ v ∈ ℓ.treatedRegion 𝒳, l ≤ (h𝒳.chainNewSeq hL).siteDist y v) →
      unitNorm ((U₂).extend 1).toConfig J.fluctuation ((𝔖₂).D.spacingAt y) y ≤
        K * (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 y +
        B * Real.exp (-(η * l))) :
    (𝔖₁).weightedUnitNorm ν.rate ((U₁).extend 1).toConfig J.fluctuation x ≤
      K * (𝔖₃).weightedUnitNorm ν.rate ((U₃).extend 1).toConfig 𝔄 x +
      (B + Real.exp (ν.rate * (4 * C.L)) * s) * Real.exp (-(η * d)) := by
  have hsub : ∀ i, (𝔖₁).D'.Ω i ⊆ (𝔖₃).D'.Ω i := plainThird_subset hY'
  have hD (i) : (𝔖₁).D'.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i :=
    (hsub i).trans ((𝔖₃).Ω_subset i)
  refine LocalisedSetting.plainSource_transfer hD hsub hη hδ hK (by positivity) hd ?_
  intro y hy l hl
  by_cases hmem : y ∈ ℓ.treatedRegion 𝒳
  · have hRM : 2 * C.L ≤ 27 * C.L ^ 𝔫.toBoundaryParams.eMc :=
      Nat.mul_le_mul (by decide) (by
        simpa only [pow_one] using Nat.pow_le_pow_right C.L_pos hMc)
    have h := H.plainLink_patch hRM (hη.trans hδ) hy
    have hl₀ : l ≤ 0 := (hl y hmem).trans_eq (DomainSeq.siteDist_self _ _)
    have hwt := Real.one_le_exp (neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos hη hl₀))
    exact ((le_add_of_nonneg_right (unitNorm_nonneg (DomainSeq.spacingAt_pos _ _).le)).trans
      h).trans ((le_add_of_nonneg_left hB).trans ((le_mul_of_one_le_right (by positivity)
        hwt).trans (le_add_of_nonneg_left
          (mul_nonneg hK LocalisedSetting.weightedUnitNorm_nonneg))))
  obtain ⟨hy₂, hy₂', hu⟩ := plainThirdSites (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Z := Z)
    hY hy hmem J.fluctuation
  exact hu.trans ((h₂ y hy₂ hy₂' l hl).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (Real.exp_nonneg _))))

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
