module

public import CoreLean.NearDerivGeom
public import CoreLean.NearDerivNorm
public import CoreLean.CubeHolder
public import CoreLean.SFShellDecay
public import CoreLean.LocalUnitsSource
public import CoreLean.SFFarTerm
public import CoreLean.SS4a

@[expose] public section

/-! # `prop:near-derivatives`: the field of the data, `eq:near-field-derivative`

Proof of `prop:near-derivatives`, "The field of the data": "Let `B` lie in the polydisc `‖B‖_∞ < C_dε_*`, let `δB` be a
function on the bonds of the layers, and let `D ≔ dist(X, supp δB)`. […] By Lemma `lem:background-direction`(ii) for
`𝖲_j`, which applies because `27M_c ⩾ r₁(½, ⅛δ_⋆) ⩾ r₁(½, δ₂)` by `eq:layer-condition` […] By Lemma
`lem:background-direction`(iii) with `β = β_d ⩽ β_b`, the Hölder quotient of the first differences of `K` between `x` and
`x'`, in the unit `a_j`, is at most `C_Ke^{5δ₂/2}e^{−½δ₂D/a_j}‖δB‖_∞`. Hence […] `eq:near-field-derivative`."

The field of the chart is `𝓗(B) = φ(B − E(B)) + 𝒳(B)` (`retainedSupportMovedForm`), `φ` the comparison solution at the
trivial configuration, `E` the exterior data and `𝒳` the exterior form, which vanishes on the bonds of the inner domain
(`exteriorForm_inner`). The sites read by `‖·‖_X` are at most `2a₀` from `X ⊂ Z^{∼−1}`, so that their bonds lie in the
inner domain (`zone_inner`) and they have the scale `j` (`zone_sc`); there `D𝓗(B)[u] = Dφ(b)[u − E(u)]`, `b = B − E(B)`
(`zoneH_fderiv_inner`), which `retained_supported_background_direction` bounds with the factors `e^{−½δ d(y, s)}`, `s` the
support of `u − E(u)` and `y` the block centre of the site or a site of the cover of a pair. The distance is measured in
`ℓ^∞` on the fine lattice in the unit `a_j` (`supportDist`, the least `|x − c_-|_∞/a_j` over the sites `x` of `X` and the
first ends `c_-` of the bonds of the support of `u`; the core's `ℓ¹` bound implies the `ℓ^∞` one used here, and its
consumers measure in `ℓ^∞`). Since every site of the cover is within `a_j` of a site of `X` and the scales of `𝖲_j` are at
most `j`, `d(y, s) ⩾ supportDist − 1` (`dirDist_ge`, from `dF_ge_dinf`).

The exponent `β_d ⩽ β_b` is the core's definition `β_b = ½(1 + β_d)`; the Lean constants carry `β_b` as a field of
`DerivedConstants`, so the inequality is a hypothesis of the statement.
* `zone_partition`, `zone_r1_le`, `zoneOne_value`, `zoneH_inner`, `zoneH_fderiv_inner`, `mem_pairBox_of`,
  `left_mem_pairBox`, `right_mem_pairBox`, `supportDist`, `supportDist_nonneg`, `zone_Ω_succ`, `zone_sc_le`,
  `dirDist_ge`, `zoneCH`, `zone_field_deriv_decay`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet BlockFormDirichlet.LayerBump Transports
  SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- **`L² ≤ RM`** on the reblocked minimal sequence of `Z` (as `cube_partition`). -/
theorem zone_partition {hG : G.LieInput} (Q : PairSetting hG S) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) : ((zoneT S Q Z j hj).L : ℝ) ^ 2 ≤ (zoneT S Q Z j hj).toDomSeq.RM := by
  rw [toDomSeq_RM]
  have hcond := Q.isMc.1.1
  rw [Q.layer_R₂, Q.layer_M₁] at hcond
  obtain ⟨-, -, hR₂, -⟩ := hP₀
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hR₂L : (S.L : ℝ) ≤ Q.P.R₂ := by
    rw [e_R₂, hSL]
    have : R₀.L ≤ P₀.R₂ := by nlinarith only [hR₂]
    exact_mod_cast this
  have hM₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ Q.P.m₁ := one_le_pow₀ hL
  have hRM : (((zoneT S Q Z j hj).R * (zoneT S Q Z j hj).L ^ (zoneT S Q Z j hj).mM : ℕ) : ℝ) =
      27 * (S.L : ℝ) ^ Q.mc := by
    change ((27 * S.L ^ (Q.mc - Q.P.m₁) * S.L ^ Q.P.m₁ : ℕ) : ℝ) = _
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel Q.m₁_le]
    push_cast; ring
  rw [hRM]
  change (S.L : ℝ) ^ 2 ≤ _
  have h1 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) * (Q.P.R₂ : ℝ) * (S.L : ℝ) ^ Q.P.m₁ := by
    have := mul_le_mul_of_nonneg_left hR₂L (by positivity : (0 : ℝ) ≤ S.L)
    nlinarith only [this, hM₁, (by positivity : (0 : ℝ) ≤ S.L * Q.P.R₂)]
  linarith only [h1, hcond, (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ Q.mc)]

/-- **`r₁(½, δ) ≤ 27M_c`** on the reblocked minimal sequence of `Z` (as `cube_r1_le`). -/
theorem zone_r1_le {hG : G.LieInput} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) :
    ((zoneT S Q Z j hj).toContSeq).r1 (1 / 2) Q.P.δ ≤
      (((zoneT S Q Z j hj).R * (zoneT S Q Z j hj).L ^ (zoneT S Q Z j hj).mM : ℕ) : ℝ) := by
  obtain ⟨-, hlog, hr1, -⟩ := Q.isMc.1
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hlogL : 0 < Real.log S.L := Real.log_pos (by linarith only [hL3])
  have hMc : 0 < (S.L : ℝ) ^ Q.mc := by positivity
  have hstar : 0 < Q.layer.δStar := by
    by_contra h
    push Not at h
    have : 27 * Q.layer.δStar * (S.L : ℝ) ^ Q.mc ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) hMc.le
    linarith only [hlog, this, hlogL]
  have hδ₂ : (1 / 8) * Q.layer.δStar ≤ Q.P.δ := by
    rw [← Q.layer_δ₂]
    unfold LayerConditionData.δStar
    have h1 : min Q.layer.δ₀ (min Q.layer.δ₁ Q.layer.δ₂) ≤ Q.layer.δ₂ := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 0 < min Q.layer.δ₀ (min Q.layer.δ₁ Q.layer.δ₂) := by
      unfold LayerConditionData.δStar at hstar; linarith only [hstar]
    linarith only [h1, h2]
  have hanti := blockR1_anti S.Lpos (by norm_num : (0 : ℝ) < 1 / 2) (mul_pos (by norm_num) hstar) le_rfl hδ₂
  have hRM : (((zoneT S Q Z j hj).R * (zoneT S Q Z j hj).L ^ (zoneT S Q Z j hj).mM : ℕ) : ℝ) =
      27 * (S.L : ℝ) ^ Q.mc := by
    change ((27 * S.L ^ (Q.mc - Q.P.m₁) * S.L ^ Q.P.m₁ : ℕ) : ℝ) = _
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel Q.m₁_le]
    push_cast; ring
  rw [hRM]
  exact hanti.trans hr1

/-- The trivial configuration of the chart is `id`. -/
theorem zoneOne_value {hG : G.LieInput} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) :
    supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (zoneOne (N := N) S Q Z j hj) =
      RelativeAverage.oneC := by
  funext μ y
  unfold supportedConfigValue zoneOne restrictSupport
  split_ifs <;> rfl

variable {S}

/-- **`𝓗(B) = φ(B − E(B))` on the bonds of the inner domain.** -/
theorem zoneH_inner {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {hj : j ≤ S.k} (c : ZoneChart S Q Z j hj) (B : LBond (zoneT S Q Z j hj) → Mat) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf ((zoneT S Q Z j hj).ef ⁻¹' zoneΩ S Q Z j hj) μ) :
    zoneH c B μ x = retainedSupportedComparisonSolution (S := zoneT S Q Z j hj) hG (zoneΩ S Q Z j hj)
      (supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (zoneOne S Q Z j hj))
      (zoneV0 S Q Z j hj) c.D c.F₀
      (B - retainedSupportExteriorData (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (zoneΩ S Q Z j hj) B) μ x := by
  have h := exteriorForm_inner (N := N) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) _ c.hΩ B μ x hx
  have e : zoneH c B μ x = retainedSupportedComparisonSolution (S := zoneT S Q Z j hj) hG (zoneΩ S Q Z j hj)
      (supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (zoneOne S Q Z j hj))
      (zoneV0 S Q Z j hj) c.D c.F₀
      (B - retainedSupportExteriorData (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (zoneΩ S Q Z j hj) B) μ x +
      retainedSupportExteriorForm (S := zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) _ c.hΩ B μ x := rfl
  rw [e, h, add_zero]

open Classical in
/-- **`D𝓗(B)[u] = Dφ(b)[u − E(u)]` on the bonds of the inner domain**, `b = B − E(B)`. -/
theorem zoneH_fderiv_inner {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {hj : j ≤ S.k} (c : ZoneChart S Q Z j hj) (B : LBond (zoneT S Q Z j hj) → Mat) (hBl : ∀ cb, B cb ∈ G.lieC)
    (hBr : ‖B‖ < Q.P.C_d * cubeEps S Q) (u : LBond (zoneT S Q Z j hj) → Mat) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf ((zoneT S Q Z j hj).ef ⁻¹' zoneΩ S Q Z j hj) μ) :
    fderiv ℂ (zoneH c) B u μ x = fderiv ℂ (retainedSupportedComparisonSolution (S := zoneT S Q Z j hj) hG (zoneΩ S Q Z j hj)
      (supportedConfigValue (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (zoneOne S Q Z j hj))
      (zoneV0 S Q Z j hj) c.D c.F₀)
      (B - retainedSupportExteriorData (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (zoneΩ S Q Z j hj) B)
      (u - retainedSupportExteriorData (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) (zoneΩ S Q Z j hj) u) μ x := by
  set W := SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z
  set Ω := zoneΩ S Q Z j hj
  set φ := retainedSupportedComparisonSolution (S := zoneT S Q Z j hj) hG Ω
      (supportedConfigValue (zoneT S Q Z j hj) W (zoneOne S Q Z j hj)) (zoneV0 S Q Z j hj) c.D c.F₀ with hφ
  -- the mask `B ↦ B − E(B)` is linear
  let mask : (LBond (zoneT S Q Z j hj) → Mat) →L[ℂ] (LBond (zoneT S Q Z j hj) → Mat) :=
    ContinuousLinearMap.pi fun cb =>
      if cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' W) \
        retainedLayerBonds (zoneT S Q Z j hj) Ω then 0 else ContinuousLinearMap.proj cb
  have hmask : ∀ V, mask V = V - retainedSupportExteriorData W Ω V := fun V => by
    funext cb
    simp only [mask, ContinuousLinearMap.pi_apply, Pi.sub_apply, retainedSupportExteriorData]
    split_ifs <;> simp
  -- the analyticity of `φ` and of `𝓗`
  obtain ⟨hbn, hbl⟩ := norm_sub_exterior_le hG W Ω B hBl
  have hφa : AnalyticAt ℂ φ (mask B) := by
    rw [hmask]
    exact (c.inner.2 _ hbl (hbn.trans hBr.le)).1
  obtain ⟨-, -, hAll⟩ := c.move
  have hHa : AnalyticAt ℂ (zoneH c) B := (hAll B hBr hBl).1
  -- the value at `(μ, x)`
  have hev : (fun V => zoneH c V μ x) = fun V => evL S μ x (φ (mask V)) := funext fun V => by
    rw [zoneH_inner c V μ x hx, hmask]
    rfl
  have h1 : fderiv ℂ (zoneH c) B u μ x = fderiv ℂ (fun V => zoneH c V μ x) B u := by
    have h := ((evL S μ x).hasFDerivAt.comp B hHa.differentiableAt.hasFDerivAt).fderiv
    rw [show (fun V => zoneH c V μ x) = evL S μ x ∘ zoneH c from rfl, h]
    rfl
  have h2 : HasFDerivAt (fun V => evL S μ x (φ (mask V)))
      ((evL S μ x).comp ((fderiv ℂ φ (mask B)).comp mask)) B :=
    (evL S μ x).hasFDerivAt.comp B (hφa.differentiableAt.hasFDerivAt.comp B mask.hasFDerivAt)
  rw [h1, hev, h2.fderiv]
  show evL S μ x (fderiv ℂ φ (mask B) (mask u)) = _
  rw [hmask, hmask]
  rfl

variable (S)

omit [NeZero N] in
/-- **The sites of a pair lie in its box**, from the representative of `p − x` between those of `0` and `x' − x`. -/
theorem mem_pairBox_of {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) (h0 : (0 : Fin 4 → ℤ) ∈ O)
    {x x' p : Site (SequenceAverages.N0 S)}
    (hbet : ∀ ν, min 0 (x' ν - x ν).valMinAbs ≤ (p ν - x ν).valMinAbs ∧
      (p ν - x ν).valMinAbs ≤ max 0 (x' ν - x ν).valMinAbs) :
    S.ef p ∈ pairBox S O hO x x' := by
  have hinf : ∀ ν, O.inf' hO (fun o => o ν) ≤ 0 := fun ν => Finset.inf'_le (fun o => o ν) h0
  have hsup : ∀ ν, 0 ≤ O.sup' hO (fun o => o ν) := fun ν => Finset.le_sup' (fun o => o ν) h0
  set Y : Fin 4 → ℤ := fun ν => ((x ν).val : ℤ) + (p ν - x ν).valMinAbs with hY
  have hproj : WalkFamilies.projZ S Y = p := by
    funext ν
    simp only [WalkFamilies.projZ, hY]
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have ha := a0_pos S
  simp only [pairBox, mem_ofPred_eq]
  refine ⟨fun ν => a0 S * (Y ν : ℝ), fun ν => ⟨?_, ?_⟩, ?_⟩
  · apply mul_le_mul_of_nonneg_left _ ha.le
    have h1 : min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν) ≤ (p ν - x ν).valMinAbs := by
      linarith only [(hbet ν).1, hinf ν]
    have h1' : ((min 0 (x' ν - x ν).valMinAbs + O.inf' hO (fun o => o ν) : ℤ) : ℝ) ≤
        (((p ν - x ν).valMinAbs : ℤ) : ℝ) := by exact_mod_cast h1
    simp only [hY]; push_cast at h1' ⊢; linarith only [h1']
  · apply mul_le_mul_of_nonneg_left _ ha.le
    have h1 : (p ν - x ν).valMinAbs ≤ max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν) := by
      linarith only [(hbet ν).2, hsup ν]
    have h1' : (((p ν - x ν).valMinAbs : ℤ) : ℝ) ≤
        ((max 0 (x' ν - x ν).valMinAbs + O.sup' hO (fun o => o ν) : ℤ) : ℝ) := by exact_mod_cast h1
    simp only [hY]; push_cast at h1' ⊢; linarith only [h1']
  · funext ν
    rw [← hproj, WalkFamilies.ef_proj]
    simp only [a0]
    ring_nf

omit [NeZero N] in
theorem left_mem_pairBox {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) (h0 : (0 : Fin 4 → ℤ) ∈ O)
    (x x' : Site (SequenceAverages.N0 S)) : S.ef x ∈ pairBox S O hO x x' :=
  mem_pairBox_of S hO h0 fun ν => by
    rw [sub_self, ZMod.valMinAbs_zero]
    exact ⟨min_le_left _ _, le_max_left _ _⟩

omit [NeZero N] in
theorem right_mem_pairBox {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty) (h0 : (0 : Fin 4 → ℤ) ∈ O)
    (x x' : Site (SequenceAverages.N0 S)) : S.ef x' ∈ pairBox S O hO x x' :=
  mem_pairBox_of S hO h0 fun _ => ⟨min_le_right _ _, le_max_right _ _⟩

/-- **The distance of `X` from the support of `u`**, in `ℓ^∞` on the fine lattice and in the unit `a_j`: the least
`|x − c_-|_∞/L^j` over the sites `x` of `X` and the first ends `c_-` of the bonds `c` with `u(c) ≠ 0`. -/
def supportDist {V : Type*} [Zero V] (T : SeqDom) (X : Set (Tor (ellT T.L T.mT))) (j : ℕ) (u : LBond T → V) : ℝ :=
  sInf ((fun p : Site (SequenceAverages.N0 T) × LBond T =>
    (Blocks.dinf p.1 (initialFine T p.2) : ℝ) / (T.L : ℝ) ^ j) '' {p | T.ef p.1 ∈ X ∧ u p.2 ≠ 0})

theorem supportDist_le {V : Type*} [Zero V] (T : SeqDom) (X : Set (Tor (ellT T.L T.mT))) (j : ℕ)
    (u : LBond T → V) {x : Site (SequenceAverages.N0 T)} {cb : LBond T} (hx : T.ef x ∈ X) (hu : u cb ≠ 0) :
    supportDist T X j u ≤ (Blocks.dinf x (initialFine T cb) : ℝ) / (T.L : ℝ) ^ j :=
  csInf_le ⟨0, by rintro _ ⟨p, -, rfl⟩; positivity⟩ ⟨(x, cb), ⟨hx, hu⟩, rfl⟩

theorem supportDist_nonneg {V : Type*} [Zero V] (T : SeqDom) (X : Set (Tor (ellT T.L T.mT))) (j : ℕ)
    (u : LBond T → V) : 0 ≤ supportDist T X j u :=
  Real.sInf_nonneg (by rintro _ ⟨p, -, rfl⟩; positivity)

/-- **The distance from a site within `a_j` of `X` to a direction**: `d(y, s) ⩾ supportDist − 1` for a sequence with
`Ω_{j+1} = ∅` and a nonempty `s` in the support of `u`. -/
theorem dirDist_ge {V : Type*} [Zero V] (T : SeqDom) (X : Set (Tor (ellT T.L T.mT))) {j : ℕ} (hΩ : T.Ω (j + 1) = ∅)
    (u : LBond T → V) (s : Finset (LBond T)) (hs : ∀ cb ∈ s, u cb ≠ 0) (hsn : s.Nonempty)
    {x₀ y : Site (SequenceAverages.N0 T)} (hx₀ : T.ef x₀ ∈ X) (hd : Blocks.dinf x₀ y ≤ T.L ^ j) :
    supportDist T X j u - 1 ≤ retainedDirectionDistance T s y := by
  refine le_csInf (Set.Nonempty.image _ (Finset.coe_nonempty.2 hsn)) ?_
  rintro _ ⟨cb, hcb, rfl⟩
  have h1 := Lattices.SeqDom.dF_ge_dinf T hΩ y (initialFine T cb)
  have h2 := supportDist_le T X j u hx₀ (hs cb hcb)
  have h3 : (Blocks.dinf x₀ (initialFine T cb) : ℝ) ≤ Blocks.dinf x₀ y + Blocks.dinf y (initialFine T cb) := by
    exact_mod_cast Blocks.dinf_triangle x₀ y (initialFine T cb)
  have hLj : (0 : ℝ) < (T.L : ℝ) ^ j := by have := T.Lpos; positivity
  have hd' : (Blocks.dinf x₀ y : ℝ) ≤ (T.L : ℝ) ^ j := by exact_mod_cast hd
  have h4 : (Blocks.dinf x₀ (initialFine T cb) : ℝ) / (T.L : ℝ) ^ j ≤
      1 + (Blocks.dinf y (initialFine T cb) : ℝ) / (T.L : ℝ) ^ j := by
    rw [div_le_iff₀ hLj, add_mul, one_mul, div_mul_cancel₀ _ hLj.ne']
    linarith only [h3, hd']
  show supportDist T X j u - 1 ≤ T.dF y (initialFine T cb)
  linarith only [h1, h2, h4]

/-- The domains of `𝖲_j` above `j` are empty. -/
theorem zone_Ω_succ {hG : G.LieInput} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) : (zoneT (N := N) S Q Z j hj).Ω (j + 1) = ∅ := by
  show (if j + 1 ≤ j then minimalDomain S Q.P.m₁ Q.mc Z (j + 1) else ∅) = ∅
  simp

/-- The scales of `𝖲_j` are at most `j`. -/
theorem zone_sc_le {hG : G.LieInput} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) (x : Site (SequenceAverages.N0 S)) : (zoneT (N := N) S Q Z j hj).toDomSeq.sc x ≤ j := by
  by_contra hlt
  have h := (zoneT (N := N) S Q Z j hj).toDomSeq.mem_sc x
  have hmem : ∀ i, x ∈ (zoneT (N := N) S Q Z j hj).toDomSeq.Ω i ↔
      S.ef x ∈ (if i ≤ j then minimalDomain S Q.P.m₁ Q.mc Z i else ∅) := fun _ => Iff.rfl
  have hn' : ¬ ((zoneT (N := N) S Q Z j hj).toDomSeq.sc x ≤ j) := hlt
  have h2 := (hmem _).1 h
  simp only [hn', ↓reduceIte, Set.mem_empty_iff_false] at h2

/-- `c₁(½, δ) = 2²¹L⁸e^{δ}(δ/2)^{−4}` of `lem:background-direction`, which depends on `L` and `δ` only. -/
def zoneC1 {hG : G.LieInput} (Q : PairSetting hG S) : ℝ :=
  2 ^ 21 * (S.L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * Q.P.δ)) * (1 / 2 * Q.P.δ)⁻¹ ^ 4

/-- **The constant `C_H` of `eq:near-field-derivative`**: the larger of `8B₆c₁` and `C_K` of
`lem:background-direction`(ii), (iii), times `e^{δ/2}`. -/
def zoneCH {hG : G.LieInput} (Q : PairSetting hG S) : ℝ :=
  max (8 * Q.P.B₆ * zoneC1 S Q) (768 * (S.L : ℝ) ^ 3 * Q.P.B₆' * (2 ^ 15 * (S.L : ℝ) ^ 2 + 1) * zoneC1 S Q) *
    Real.exp (Q.P.δ / 2)

theorem zoneC1_nonneg {hG : G.LieInput} (Q : PairSetting hG S) : 0 ≤ zoneC1 S Q := by
  unfold zoneC1; have := Q.P.δ_pos; positivity

theorem zoneCH_nonneg {hG : G.LieInput} (Q : PairSetting hG S) : 0 ≤ zoneCH S Q := by
  unfold zoneCH
  have := Q.P.B₆_nonneg
  have := zoneC1_nonneg S Q
  exact mul_nonneg (le_max_of_le_left (by positivity)) (Real.exp_pos _).le

open Classical in
/-- **`eq:near-field-derivative`** (see the module documentation): for `X ⊂ Z^{∼−1}`, `1 ⩽ j ⩽ n`, `B` in the polydisc
of the chart and every `𝔤^c`-valued direction `u`, `‖D𝓗(B)[u]‖_X ⩽ C_He^{−½δ dist(X, supp u)/a_j}‖u‖_∞`. -/
theorem zone_field_deriv_decay {hG : G.LieInput} (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) {n j : ℕ} (hnk : n ≤ S.k)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) {Z X : Set (Tor (ellT S.L S.mT))}
    (hfar : ∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) (c : ZoneChart S Q Z j (hjn.trans hnk))
    (B : LBond (zoneT S Q Z j (hjn.trans hnk)) → Mat) (hBl : ∀ cb, B cb ∈ G.lieC)
    (hBr : ‖B‖ < Q.P.C_d * cubeEps S Q) (u : LBond (zoneT S Q Z j (hjn.trans hnk)) → Mat)
    (hul : ∀ cb, u cb ∈ G.lieC) :
    xNormF S X j Q.βd (fderiv ℂ (zoneH c) B u) ≤
      zoneCH S Q * Real.exp (-(Q.P.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X j u) * ‖u‖ := by
  classical
  have hj : j ≤ S.k := hjn.trans hnk
  have hn1 : 1 ≤ n := hj1.trans hjn
  set W := SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z with hW
  set Ω := zoneΩ S Q Z j hj with hΩ
  set U₀ := supportedConfigValue (zoneT S Q Z j hj) W (zoneOne S Q Z j hj) with hU₀
  set φ := retainedSupportedComparisonSolution (S := zoneT S Q Z j hj) hG Ω U₀ (zoneV0 S Q Z j hj) c.D c.F₀ with hφ
  set bB := B - retainedSupportExteriorData W Ω B with hbB
  set bu := u - retainedSupportExteriorData W Ω u with hbu
  obtain ⟨hbBn, hbBl⟩ := norm_sub_exterior_le hG W Ω B hBl
  obtain ⟨hbun, hbul⟩ := norm_sub_exterior_le hG W Ω u hul
  set K := fderiv ℂ φ bB bu with hK
  have hone : U₀ = RelativeAverage.oneC := zoneOne_value S Q Z hj
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  set sd := supportDist (zoneT S Q Z j hj) X j u with hsd
  set R := zoneCH S Q * Real.exp (-(Q.P.δ / 2) * sd) * ‖u‖ with hR
  have hR0 : 0 ≤ R := mul_nonneg (mul_nonneg (zoneCH_nonneg S Q) (Real.exp_pos _).le) (norm_nonneg _)
  have hδ := Q.P.δ_pos
  -- the sites of `X` and their neighbours: inner bonds and the scale `j`
  have ha := a0_pos S
  have hd1 : ∀ (z : Site (SequenceAverages.N0 S)) κ, dist (S.ef (z + unit _ κ)) (S.ef z) ≤ a0 S :=
    fun z κ => WalkFamilies.dist_ef_add_unit z κ
  have hin : ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ X → ∀ z : Site (SequenceAverages.N0 S),
      dist (S.ef z) (S.ef x) ≤ 2 * a0 S → S.ef z ∈ Ω := fun x hx z hz =>
    zone_inner S Q hM hn1 hj hfar hx hz
  have hbond : ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ X → ∀ μ ν,
      x ∈ bondsOf ((zoneT S Q Z j hj).ef ⁻¹' Ω) ν ∧
        x + unit (SequenceAverages.N0 S) μ ∈ bondsOf ((zoneT S Q Z j hj).ef ⁻¹' Ω) ν :=
      fun x hx μ ν => by
    have e1 : dist (S.ef (x + unit (SequenceAverages.N0 S) ν)) (S.ef x) ≤ 2 * a0 S := by
      linarith only [hd1 x ν, ha]
    have e2 : dist (S.ef (x + unit (SequenceAverages.N0 S) μ)) (S.ef x) ≤ 2 * a0 S := by
      linarith only [hd1 x μ, ha]
    have e3 : dist (S.ef (x + unit (SequenceAverages.N0 S) μ + unit (SequenceAverages.N0 S) ν)) (S.ef x) ≤
        2 * a0 S := by
      linarith only [hd1 (x + unit _ μ) ν, hd1 x μ, dist_triangle (S.ef (x + unit _ μ + unit _ ν))
        (S.ef (x + unit _ μ)) (S.ef x)]
    exact ⟨⟨hin x hx x (by rw [dist_self]; positivity), hin x hx _ e1⟩, ⟨hin x hx _ e2, hin x hx _ e3⟩⟩
  have hD : ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ X → ∀ μ ν,
      fderiv ℂ (zoneH c) B u ν x = K ν x ∧
        fderiv ℂ (zoneH c) B u ν (x + unit (SequenceAverages.N0 S) μ) =
          K ν (x + unit (SequenceAverages.N0 S) μ) :=
    fun x hx μ ν => ⟨zoneH_fderiv_inner c B hBl hBr u ν x (hbond x hx μ ν).1,
      zoneH_fderiv_inner c B hBl hBr u ν _ (hbond x hx μ ν).2⟩
  have hgrad : ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ X → ∀ q : Fin 4 × Fin 4,
      Transports.gradU (n := SequenceAverages.N0 S) (aC S) (fun _ _ => 1) (fderiv ℂ (zoneH c) B u) q x =
        retainedBackgroundGradient RelativeAverage.oneC K q x := fun x hx q => by
    obtain ⟨e1, e2⟩ := hD x hx q.1 q.2
    show (aC S)⁻¹ • (Ad (1 : Matˣ) (fderiv ℂ (zoneH c) B u q.2 (x + unit (SequenceAverages.N0 S) q.1)) -
        fderiv ℂ (zoneH c) B u q.2 x) =
      (aC S)⁻¹ • (Ad (1 : Matˣ) (K q.2 (x + unit (SequenceAverages.N0 S) q.1)) - K q.2 x)
    rw [e1, e2]
  have hsc : ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ X → (zoneT S Q Z j hj).toDomSeq.sc x = j :=
    fun x hx => zone_sc S Q hM hnk hj1 hjn hfar hx x (by rw [dist_self]; positivity)
  -- the bounds of `K` at the sites of `X`
  set s := Finset.univ.filter fun cb => bu cb ≠ 0 with hs_def
  have hsu : ∀ cb ∈ s, u cb ≠ 0 := fun cb hcb h0 => by
    have hb : bu cb ≠ 0 := (Finset.mem_filter.1 hcb).2
    apply hb
    simp only [hbu, Pi.sub_apply, retainedSupportExteriorData]
    split_ifs <;> simp [h0]
  have hbu0 : ¬ s.Nonempty → K = 0 := fun hs => by
    have h0 : bu = 0 := funext fun cb => by
      by_contra h
      exact hs ⟨cb, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
    rw [hK, h0, map_zero]
  have hexp : ∀ r : ℝ, sd - 1 ≤ r →
      Real.exp (-(Q.P.δ / 2) * r) ≤ Real.exp (Q.P.δ / 2) * Real.exp (-(Q.P.δ / 2) * sd) := fun r hr => by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith only [hr, hδ])
  have hc1 : ((zoneT S Q Z j hj).toContSeq).c1 (1 / 2) Q.P.δ = zoneC1 S Q := rfl
  have eL : (zoneT S Q Z j hj).L = S.L := rfl
  have ek : (zoneT S Q Z j hj).k = S.k := rfl
  have hC1 := zoneC1_nonneg S Q
  have hB6 := Q.P.B₆_nonneg
  have hB6' := Q.P.B₆'_nonneg
  have hE2 := (Real.exp_pos (-(Q.P.δ / 2) * sd)).le
  have hEd := (Real.exp_pos (Q.P.δ / 2)).le
  have hg0 : ∀ i y, retainedBackgroundGradient RelativeAverage.oneC
      (0 : Form1 N (SequenceAverages.N0 (zoneT S Q Z j hj))) i y = 0 := fun i y => by
    show (aC (zoneT S Q Z j hj))⁻¹ • (Ad (RelativeAverage.oneC i.1 y) (0 : Mat) - (0 : Mat)) = 0
    simp [Ad]
  have hval' : ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ X →
      sp S.L S.k j * ‖fun i => K i x‖ + sp S.L S.k j ^ 2 * ‖fun i => retainedBackgroundGradient RelativeAverage.oneC K i x‖
        ≤ R := fun x hx => by
    by_cases hs : s.Nonempty
    · have hdir := retained_supported_background_direction (S := zoneT S Q Z j hj) hG Ω U₀ (zoneV0 S Q Z j hj)
        c.D c.F₀ hδ hB6 hB6' Q.P.βb_lt_one.le (zone_partition S Q R₀ P₀ hP₀ hSL hSame Z hj)
        (zone_r1_le S Q Z hj) c.inner bB hbBl (hbBn.trans hBr.le) s bu hbul
        (fun cb hcb => by by_contra h; exact hcb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      obtain ⟨-, hv, -⟩ := hdir
      have h := hv ⟨bc (zoneT S Q Z j hj).toDomSeq x, SFBounds.bc_mem_detB (zoneT S Q Z j hj) x⟩ x rfl
      simp only at h
      have hy : (zoneT S Q Z j hj).toDomSeq.sc (bc (zoneT S Q Z j hj).toDomSeq x) = j :=
        (SmallFieldBlocks.sc_bc _ x).trans (hsc x hx)
      rw [hy, hc1, eL, ek] at h
      rw [← hone]
      have hdinf : Blocks.dinf x (bc (zoneT S Q Z j hj).toDomSeq x) ≤ (zoneT S Q Z j hj).L ^ j := by
        have := WalkFamilies.dinf_bc_lt (S := zoneT S Q Z j hj) x
        rw [hsc x hx] at this
        exact this.le
      have hdd := dirDist_ge (zoneT S Q Z j hj) X (zone_Ω_succ S Q Z hj) u s hsu hs (x₀ := x) hx hdinf
      have hX1 := hexp _ hdd
      refine h.trans ?_
      have hmax : 8 * Q.P.B₆ * zoneC1 S Q * Real.exp (Q.P.δ / 2) ≤ zoneCH S Q :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hEd
      calc 8 * Q.P.B₆ * zoneC1 S Q * Real.exp (-(Q.P.δ / 2) * retainedDirectionDistance (zoneT S Q Z j hj) s
            (bc (zoneT S Q Z j hj).toDomSeq x)) * ‖bu‖
          ≤ 8 * Q.P.B₆ * zoneC1 S Q * (Real.exp (Q.P.δ / 2) * Real.exp (-(Q.P.δ / 2) * sd)) * ‖u‖ := by
            gcongr
            exact hX1
        _ = 8 * Q.P.B₆ * zoneC1 S Q * Real.exp (Q.P.δ / 2) * Real.exp (-(Q.P.δ / 2) * sd) * ‖u‖ := by ring
        _ ≤ R := by rw [hR]; gcongr
    · rw [hbu0 hs]
      have e1 : (fun i => (0 : Form1 N (SequenceAverages.N0 (zoneT S Q Z j hj))) i x) = 0 := rfl
      have e2 : (fun i => retainedBackgroundGradient RelativeAverage.oneC
          (0 : Form1 N (SequenceAverages.N0 (zoneT S Q Z j hj))) i x) = 0 := funext fun i => hg0 i x
      rw [e1, e2, norm_zero, norm_zero, mul_zero, mul_zero, add_zero]
      exact hR0
  have hhol' : ∀ (i : Fin 4 × Fin 4) (x x' : Site (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S))),
      S.ef x ∈ X → S.ef x' ∈ X → x ≠ x' → Blocks.d1 x x' ≤ S.L ^ j → IsShortest x x' γ →
      sp S.L S.k j ^ 2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-Q.βd) *
        ‖retainedBackgroundGradient RelativeAverage.oneC K i x' - retainedBackgroundGradient RelativeAverage.oneC K i x‖
          ≤ R := fun i x x' γ hx hx' hne hd hγ => by
    by_cases hs : s.Nonempty
    · have hdir := retained_supported_background_direction (S := zoneT S Q Z j hj) hG Ω U₀ (zoneV0 S Q Z j hj)
        c.D c.F₀ hδ hB6 hB6' Q.P.βb_lt_one.le (zone_partition S Q R₀ P₀ hP₀ hSL hSame Z hj)
        (zone_r1_le S Q Z hj) c.inner bB hbBl (hbBn.trans hBr.le) s bu hbul
        (fun cb hcb => by by_contra h; exact hcb (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      obtain ⟨-, -, hh⟩ := hdir
      have h := hh x x' hne (by rw [hsc x hx, hsc x' hx']) (by rw [hsc x hx]; exact hd) γ hγ Q.βd Q.βd_pos.le hβd i
      simp only at h
      have hholU : U₀.hol γ = 1 := by rw [hone]; exact RelativeAverage.hol_oneC γ
      rw [hsc x hx, hholU, Ad_one, hc1, eL, ek] at h
      rw [← hone]
      -- the distance of the cover of the pair
      have hcov : sd - 1 ≤ retainedDirectionPairDistance (zoneT S Q Z j hj) s x x' := by
        have hmem : bc (zoneT S Q Z j hj).toDomSeq x ∈ retainedDirectionCover (zoneT S Q Z j hj) x x' := by
          unfold retainedDirectionCover
          refine Finset.mem_filter.2 ⟨?_, Or.inl ?_⟩
          · rw [SFBounds.B_eq_detB]; exact SFBounds.bc_mem_detB (zoneT S Q Z j hj) x
          · exact lt_of_lt_of_eq (WalkFamilies.dinf_bc_lt (S := zoneT S Q Z j hj) x)
              (congrArg (fun e => (zoneT S Q Z j hj).L ^ e) (SmallFieldBlocks.sc_bc _ x).symm)
        refine le_csInf ⟨_, Set.mem_image_of_mem _ hmem⟩ ?_
        rintro _ ⟨y', hy', rfl⟩
        have hy'' : y' ∈ retainedDirectionCover (zoneT S Q Z j hj) x x' := hy'
        unfold retainedDirectionCover at hy''
        have hpow : (zoneT S Q Z j hj).L ^ (zoneT S Q Z j hj).toDomSeq.sc y' ≤ (zoneT S Q Z j hj).L ^ j :=
          Nat.pow_le_pow_right (zoneT S Q Z j hj).Lpos (zone_sc_le S Q Z hj y')
        rcases (Finset.mem_filter.1 hy'').2 with h1 | h1
        · exact dirDist_ge (zoneT S Q Z j hj) X (zone_Ω_succ S Q Z hj) u s hsu hs (x₀ := x) hx (h1.le.trans hpow)
        · exact dirDist_ge (zoneT S Q Z j hj) X (zone_Ω_succ S Q Z hj) u s hsu hs (x₀ := x') hx' (h1.le.trans hpow)
      have hX1 := hexp _ hcov
      refine h.trans ?_
      have hmax : 768 * (S.L : ℝ) ^ 3 * Q.P.B₆' * (2 ^ 15 * (S.L : ℝ) ^ 2 + 1) * zoneC1 S Q *
          Real.exp (Q.P.δ / 2) ≤ zoneCH S Q :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hEd
      have hCK : 0 ≤ 768 * (S.L : ℝ) ^ 3 * Q.P.B₆' * (2 ^ 15 * (S.L : ℝ) ^ 2 + 1) * zoneC1 S Q := by positivity
      calc 768 * (S.L : ℝ) ^ 3 * Q.P.B₆' * (2 ^ 15 * (S.L : ℝ) ^ 2 + 1) * zoneC1 S Q *
            Real.exp (-(Q.P.δ / 2) * retainedDirectionPairDistance (zoneT S Q Z j hj) s x x') * ‖bu‖
          ≤ 768 * (S.L : ℝ) ^ 3 * Q.P.B₆' * (2 ^ 15 * (S.L : ℝ) ^ 2 + 1) * zoneC1 S Q *
            (Real.exp (Q.P.δ / 2) * Real.exp (-(Q.P.δ / 2) * sd)) * ‖u‖ := by
            gcongr
        _ = 768 * (S.L : ℝ) ^ 3 * Q.P.B₆' * (2 ^ 15 * (S.L : ℝ) ^ 2 + 1) * zoneC1 S Q * Real.exp (Q.P.δ / 2) *
            Real.exp (-(Q.P.δ / 2) * sd) * ‖u‖ := by ring
        _ ≤ R := by rw [hR]; gcongr
    · rw [hbu0 hs, hg0 i x', hg0 i x, sub_zero, norm_zero, mul_zero]
      exact hR0
  -- the three numbers of `‖·‖_X`
  have hsp2 : 0 < sp S.L S.k j ^ 2 := by positivity
  refine max_le (max_le ?_ ?_) ?_
  · rw [mul_comm, ← le_div_iff₀ hsp]
    refine (supOn_le_iff (div_nonneg hR0 hsp.le)).2 fun q hq => ?_
    rw [le_div_iff₀ hsp, (hD q.2 hq.1 q.1 q.1).1]
    have h1 : ‖K q.1 q.2‖ ≤ ‖fun i => K i q.2‖ := norm_le_pi_norm (fun i => K i q.2) q.1
    have h2 := hval' q.2 hq.1
    have h3 : 0 ≤ sp S.L S.k j ^ 2 * ‖fun i => retainedBackgroundGradient RelativeAverage.oneC K i q.2‖ := by
      positivity
    nlinarith only [h1, h2, h3, hsp]
  · rw [mul_comm, ← le_div_iff₀ hsp2]
    refine (supOn_le_iff (div_nonneg hR0 hsp2.le)).2 fun q hq => ?_
    rw [le_div_iff₀ hsp2, hgrad q.2.2 hq.1 (q.1, q.2.1)]
    have h1 : ‖retainedBackgroundGradient RelativeAverage.oneC K (q.1, q.2.1) q.2.2‖ ≤
        ‖fun i => retainedBackgroundGradient RelativeAverage.oneC K i q.2.2‖ := norm_le_pi_norm
          (fun i => retainedBackgroundGradient RelativeAverage.oneC K i q.2.2) (q.1, q.2.1)
    have h2 := hval' q.2.2 hq.1
    have h3 : 0 ≤ sp S.L S.k j * ‖fun i => K i q.2.2‖ := by positivity
    nlinarith only [h1, h2, h3, hsp2]
  · rw [mul_comm, ← le_div_iff₀ hsp2]
    refine (holderNormOn_le_iff (div_nonneg hR0 hsp2.le)).2 fun i x x' γ hP hne hd hγ => ?_
    have h0 : (0 : Fin 4 → ℤ) ∈ squareOffsets i.1 i.2 := by simp [squareOffsets]
    have hx : S.ef x ∈ X := hP (left_mem_pairBox S _ h0 x x')
    have hx' : S.ef x' ∈ X := hP (right_mem_pairBox S _ h0 x x')
    have hhol1 : Config.hol (fun _ _ => (1 : Matˣ) : Config N (SequenceAverages.N0 S)) γ = 1 :=
      RelativeAverage.hol_oneC γ
    rw [hhol1, Ad_one, hgrad x hx i, hgrad x' hx' i, le_div_iff₀ hsp2]
    have h := hhol' i x x' γ hx hx' hne hd hγ
    calc ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-Q.βd) * ‖retainedBackgroundGradient RelativeAverage.oneC K i x' -
          retainedBackgroundGradient RelativeAverage.oneC K i x‖ * sp S.L S.k j ^ 2 =
        sp S.L S.k j ^ 2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-Q.βd) *
          ‖retainedBackgroundGradient RelativeAverage.oneC K i x' -
            retainedBackgroundGradient RelativeAverage.oneC K i x‖ := by ring
      _ ≤ R := h

end RetainedSmallField
end CoreLean

end
