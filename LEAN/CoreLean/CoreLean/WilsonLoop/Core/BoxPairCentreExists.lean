module

public import CoreLean.WilsonLoop.Core.BoxGeneralLandau
public import CoreLean.WilsonLoop.Core.BoxPairLabel
public import CoreLean.WilsonLoop.Core.LabelDataAtRealPair
public import CoreLean.WilsonLoop.Core.MinimiserTests
public import CoreLean.WilsonLoop.Core.SupportMovedBase

/-!
# The centre of the box at a pair exists

`def:box-pair` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) builds the box at a pair
`(𝐔, 𝐉)` about the box of a gauge field `U`.  What it uses of `U` is the structure
`CubeTestParams.IsBoxPairCentre`.  This file proves it for an outer field with small plaquettes, at
which `prop:free-data` and `prop:box-general` hold, together with the fact that the gauge
transformation of the gauged move of `1` by `𝔸_0` has values in `G`.

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.boxPairCentre`: the centre of an outer field `V`: the
  background `U^r_0` is continued by the straight extension of `V^r_Λ`.
* `CoreLean.WilsonLoop.CubeTestParams.IsMoveGaugeReal`: the gauge transformation of the gauged move
  of `1` by `𝔸_0` has values in `G`.
* `CoreLean.WilsonLoop.Label.boxPairCentreAt`: the same for a component of a label, with the
  polydisc of the radius `2ε` for the function `B(B')`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isBoxPairCentre`: it is a centre, for a
  pair of regions of `prop:free-data`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isBoxPairCentreAt`: the same for a small and
  old component of a label, with the numbers of `prop:free-data` and `prop:box-general`.

## References

* Core, `def:box-pair`, `prop:box-pair`, `prop:box-general`, `prop:free-data`(iii), `thm:support`,
  `lem:average-domain`(ii), `lem:admissible-explicit`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CubeTestParams

variable {C : CubeSystem} (P : CubeTestParams C G)

/-- **The centre of the box at a pair, of an outer field `V`** (Core, before `def:box-pair`): the
function `B(B')` on the polydisc of the radius `ε` with the bound `β`, the background `U^r_0`
continued by the straight extension of `V^r_Λ`, and the background fields on `X` and `Λ_X` on
polydiscs of the radius `ρ` with the bound `B₆`. -/
def boxPairCentre (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k)
    (Z Λ : Finset (Site C.size)) (s : ℝ) (h : LatticeSymm (C.cellNum n))
    (V : GField G (C.cellNum n)) (ε β ρ B₆ : ℝ) : BoxPairCentre C n G where
  outer := V
  outerRadius := ε
  outerBound := β
  field := (P.boxMinimiser 𝔱 n hn Z Λ s h V).extend
    (straightExt C.toScales n hn (P.boxBackground 𝔱 n hn Z Λ s h V))
  radius := ρ
  boxRadius := ρ
  bound := B₆

/-- **The gauge transformation of the gauged move of `1` by `𝔸_0` has values in `G`** (Core,
`lem:admissible-explicit`, for the form `𝔸_0` of `prop:box-general`(iii) at the centre `z` of a box
at a pair).  It is the hypothesis under which the gauge transformation `u_0` has values in `G`
(`IsBoxPairCentre.exists_boxGauge`, `Label.IsSmallOld.exists_boxPairReference_eq_averages`). -/
def IsMoveGaugeReal [NeZero N] (n : ℕ) (hn : n ≤ C.k) (Λ : Finset (Site C.size))
    (z : BoxPairCentre C n G) : Prop :=
  ∀ x, (P.freeSeq n hn Λ).moveGauge (P.boxForm n hn Λ z.field z.boxRadius z.bound) 1 x ∈ G.carrier

end CubeTestParams

variable [NeZero N]

/-- **The centre of the box at a pair exists, for a pair of regions of `prop:free-data`** (Core,
before `def:box-pair`, and the proof of `prop:box-pair`, "the functions which occur are defined at
their arguments"): there is a number
`c > 0`, depending on the numbers `K` of `thm:minimiser` and `Kd` of `thm:background-field` only,
with the following property.  Let `Z ⊃ Λ` be regions of `prop:free-data`, let the conclusion of
`prop:box-general`(i) hold at the outer field `V` with bounds `ε_p ≤ c` and `α + ε_b ≤ c`, and let
the function `B(B')` of `prop:free-data`(iii) exist at `V` on the polydisc of the radius `ε`.  Then
`boxPairCentre` is the centre of a box at a pair, and the gauge transformation of the gauged move of
`1` by `𝔸_0` has its values in `G` (`IsMoveGaugeReal`).  The base on `Z` is that of
`lem:support-moved-minimiser` (`HasSupportMovedMinimiser`), so that nothing is asked of `V` beyond
`Z`. -/
theorem HasSupportMovedMinimiser.exists_isBoxPairCentre {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {L : ℕ} (hL28 : 28 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c : ℝ, 0 < c ∧ ∀ (C : CubeSystem), C.L = L → ∀ (eMc : ℕ) (heMc : eMc ≤ C.mT), eMc ≤ C.eM₂ →
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ (t : RetainedGauge.TransportRule) (n : ℕ) (hn : n ≤ C.k)
      (Z Λ : Finset (Site C.size)), C.IsFreeDataRegion n hn Z Λ →
      ∀ (s : ℝ) (V : GField G (C.cellNum n)) (εp εb α ε β : ℝ),
      (K.cubeTestParams hr hG C eMc heMc).BoxBackgroundProperty
        (TransportRule.ofRetained C.toScales hr hG t) n hn Z Λ s V εp εb α →
      εp ≤ c → 0 ≤ εb → 0 ≤ α → α + εb ≤ c → 0 ≤ ε →
      (∃ Bf, (K.cubeTestParams hr hG C eMc heMc).IsFreeDataFamily
        (TransportRule.ofRetained C.toScales hr hG t) n hn Z Λ s V V ε β Bf) →
      ∀ (σ : Equiv.Perm (Fin 4)) (η : Fin 4 → Bool) (z : BoxPairCentre C n G),
      z = (K.cubeTestParams hr hG C eMc heMc).boxPairCentre
        (TransportRule.ofRetained C.toScales hr hG t) n hn Z Λ s (LatticeSymm.signedPerm σ η) V ε β
          (Kd.trivialRadius K.a₁v) Kd.B₆ →
      (K.cubeTestParams hr hG C eMc heMc).IsBoxPairCentre
        (TransportRule.ofRetained C.toScales hr hG t) n hn Z Λ s (LatticeSymm.signedPerm σ η) z
          K.B₃ ∧
      (K.cubeTestParams hr hG C eMc heMc).IsMoveGaugeReal n hn Λ z := by
  obtain ⟨C', hC', c₁, hc₁, hlan⟩ := hS.exists_boxLandauProperty hL28 hK
  obtain ⟨ρ', hρ', hgauge⟩ := DomainSeq.exists_moveGauge_one_mem (N := N) hG L
  simp only [DomainSeq.spacingAt_eq_vectorBlockSpacing] at hgauge
  obtain ⟨c₂, hc₂, hav⟩ := exists_fieldAverage_extend_eq_complexAverage (N := N) hr L
  have hC₀ : 0 < C' := zero_lt_one.trans_le hC'
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast K.L_pos
  have hB₆ := Kd.B₆_nonneg
  have hCd : 0 < Kd.Cd := zero_lt_one.trans_le Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  have hCd1 : 1 ≤ Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  have ha₁ := K.a₁v_pos
  have ha₀ := K.a₀v_pos
  have hreg : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos K.L_pos
  have hrad : 0 < Kd.trivialRadius K.a₁v := mul_pos hCd (div_pos ha₁ hCd')
  have hN : (0 : ℝ) < 6 * N := mul_pos (by norm_num) (Nat.cast_pos.2 (NeZero.pos N))
  have hrpos := hr.pos
  -- the smallness of `α + ε_b`, of `ε_p`, and of `ϑ = C'(α + ε_b)`
  set c := min (min (min c₁ c₂) (min (K.a₁v / Kd.Cd') (K.a₀v / (6 * N))))
    (min (min (K.a₁v / (2 * L ^ 2)) (regAvgSmallConst G r L / L ^ 2))
      (min (r / C') (min (Kd.trivialRadius K.a₁v / (2 * C')) (ρ' / (2 * (Kd.B₆ + 1) * C')))))
    with hc
  refine ⟨c, by positivity, ?_⟩
  intro C hL eMc heMc hM₂ hMc t n hn Z Λ hR s V εp εb α ε β H hεp hεb hα hsum hε hBf σ η z hz
  subst hL
  simp only [hc, le_min_iff] at hεp hsum
  obtain ⟨⟨-, hεp₁, -⟩, -⟩ := hεp
  obtain ⟨⟨⟨h₁, h₂⟩, -, h₃⟩, ⟨h₄, h₅⟩, h₆, h₇, h₈⟩ := hsum
  rw [le_div_iff₀ (by positivity)] at h₃ h₄ h₅ h₆ h₇ h₈
  have hεp₂ : εp ≤ K.a₁v := hεp₁.trans (div_le_self ha₁.le hCd1)
  have hL2 : (0 : ℝ) < (C.L : ℝ) ^ 2 := by positivity
  set P := K.cubeTestParams hr hG C eMc heMc with hP
  set 𝔱 := TransportRule.ofRetained C.toScales hr hG t with h𝔱
  have hMc' : K.R₂ * K.M₁ ≤ C.L ^ eMc :=
    le_trans (by nlinarith [C.L_pos, Nat.zero_le (K.R₂ * K.M₁)]) hMc
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc'
  have hfZ := K.fits_freeSeq (hr := hr) (hG := hG) (heMc := heMc) (hn := hn) (Z := Z) rfl hMc'
  let W := P.freeSeqSupport (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hfZ) K.R₂_pos
    (pow_pos C.L_pos _) hMc' hM₂ (hR.isUnion.of_dvd (C.pi_side_dvd_r hn))
  have hZ := hK.minimiserHyp hfZ W
  -- the background `U^r_0` and its continuation
  have hdef : P.IsFreeDefined 𝔱 n hn Z (P.boxBackground 𝔱 n hn Z Λ s (LatticeSymm.signedPerm σ η)
      V) := hR.isFreeDefined_of_plaqSmallOn hZ.toMinimiserUniquenessHyp (H.plaqSmallOn σ η) hεp₂
  have hF : SupportField.restrict Z z.field =
      P.boxMinimiser 𝔱 n hn Z Λ s (LatticeSymm.signedPerm σ η) V := by
    rw [hz]
    exact SupportField.restrict_extend _ _
  have hregF := H.mem_regularFields σ η
  have hmin := (CubeTestParams.freeMinimiser_spec hdef).1
  have hregF' := hregF
  rw [← hF] at hregF'
  -- the averages in `Λ`, and the setting of the Landau gauge
  have hav' := (hlan C rfl eMc heMc hM₂ hMc t n hn Z Λ hR s V εp εb α H hεp₂ hεb hα h₁ σ η z.field
    hF ∅ (fun _ h ↦ absurd h (notMem_empty _))).norm_fieldAverage_sub_one_le
  have hϑ : 0 ≤ C' * (α + εb) := by positivity
  have hϑr : C' * (α + εb) ≤ r := by linarith
  have hset := hS.isLandauSetting hK rfl hMc hM₂ hR (F := z.field) hα (by nlinarith) (by nlinarith)
    hregF' hdef.1 (hF ▸ hmin) (ε := K.a₁v / Kd.Cd') (by positivity)
    (mul_div_cancel₀ _ hCd'.ne').le hϑ hϑr (by
      change _ ≤ Kd.trivialRadius K.a₁v
      linarith) hav'
  have hΛΩ : Λ ⊆ (P.freeSeq n hn Z).Ω n := (subset_siteNbhd _ _).trans
    (hR.siteNbhd_subset_freeSeq_Ω P hL28 hM₂ hM₁)
  have hz₁ : z.outer = V := by rw [hz]; rfl
  have hz₂ : z.boxRadius = Kd.Cd * (K.a₁v / Kd.Cd') := by rw [hz]; rfl
  have hz₃ : z.bound = Kd.B₆ := by rw [hz]; rfl
  have hset' : P.IsLandauSetting n hn Λ z.field z.boxRadius z.bound K.B₃ := by
    rw [hz₂, hz₃]
    exact hset
  have hgoal : P.IsMoveGaugeReal n hn Λ z :=
    hset'.moveGauge_boxForm_mem (hz₃ ▸ hB₆) (t := 2 * (C' * (α + εb))) (by positivity)
      (by rw [hz₃]; nlinarith) (hgauge rfl _ hset'.uniqueness.two_mul_L_le)
      (CubeTestParams.norm_dataRows_boxAverageData_le hϑ hϑr hav')
  refine ⟨{ hset' with
    isFreeDataRegion := hR
    twentyEight_le_L := hL28
    eMc_le := hM₂
    M₁_le := hM₁
    outerRadius_nonneg := by rw [hz]; exact hε
    exists_isFreeDataFamily := by rw [hz]; exact hBf
    hasFreeCriticalOrbit := hz₁ ▸ H.orbit
    isFreeDefined := hz₁ ▸ hdef
    restrict_field := hz₁ ▸ hF
    isBase := by
      rw [hz]
      exact hS _ hfZ _ W hMc le_rfl _ _ _ (by positivity) (mul_div_cancel₀ _ hCd'.ne').le
        ((hR.isRegularData_freeSeq P (H.plaqSmallOn σ η)).mono hεp₁) hmin _ (hz ▸ hF)
    complexAverage_field := fun i hi hin b hb ↦ ?_ }, hgoal⟩
  -- the averages in `Λ` read cells in the domains of the sequence of `Z`
  have hcells := (hR.bondCells_subset hi hin hb).trans hR.subset
  have hbΩ : b ∈ C.bondsMeeting i hi ((P.freeSeq n hn Z).Ω i) := Scales.mem_bondsMeeting.2
    (.inl ((P.freeSeq n hn Z).Ω_anti hin (hΛΩ (Scales.mem_bondsWithin.1 hb).1)))
  have key := hav rfl (P.freeSeq n hn Z) hZ.two_mul_L_le hG hα (by linarith) hregF' rfl z.field hi b
    hbΩ hcells
  rw [SupportField.extend_restrict] at key
  exact key.symm

/-! ### The components of a label -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : ROperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4))

/-- **The centre of the box at a pair of a component `X`, for the outer field `V` and `ε`** (Core,
before `def:box-pair`), at the numbers `c₉`, `B₈` of `prop:free-data`: the function `B(B')` is taken
on the polydisc of the radius `2ε`, so that the fields `B'` with `‖B'‖_∞ ≤ ε` lie in its interior,
with the bound `B₈ M⁶ · 2ε`. -/
def boxPairCentreAt (c₉ B₈ ρ B₆ ε : ℝ) (V : GField G (C.cellNum n)) : BoxPairCentre C n G :=
  𝔫.cubeTest.boxPairCentre 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R) V
    (2 * ε) (B₈ * (C.M : ℝ) ^ 6 * (2 * ε)) ρ B₆

end Label

/-- **The box at a pair has a centre** (Core, before `def:box-pair`): let `c₉`, `B₈` be numbers of
`prop:free-data` and `c₁₀`, `C₁₄` numbers of `prop:box-general`(i).  There is `0 < c₁₀' ≤ c₁₀` such
that for every small and old component `X` of a label, every `ε > 0` with `M^{16} ε ≤ 5 c₁₀'` and
`M^5 R_n ε ≤ 5 c₁₀'` (`eq:box-general-smallness`), and every field `V` whose plaquettes in `X` are
at most `ε`, `Label.boxPairCentreAt` is the centre of the box at
a pair (`Label.IsBoxPairCentreAt`), and the gauge transformation of the gauged move of `1` by `𝔸_0`
has its values in `G` (`CubeTestParams.IsMoveGaugeReal`).  These are the two hypotheses of
`Label.IsSmallOld.exists_boxPairReference_eq_averages` on the values of the reference field `V_0[U]`
at a gauge field. -/
theorem HasSupportMovedMinimiser.exists_isBoxPairCentreAt {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {L : ℕ} (hL28 : 28 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {c₉ B₈ c₁₀ C₁₄ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ c₁₀' : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ ∀ (C : CubeSystem) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ t : RetainedGauge.TransportRule, 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx),
      ℓ.IsSmallOld P.toOperationParams X →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ R : SignedPerm (Fin 4),
      ℓ.IsBoxPairCentreAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) K.B₃ ∧
      𝔫.cubeTest.IsMoveGaugeReal n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)
        (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) := by
  obtain ⟨c, hc₀, H⟩ := hS.exists_isBoxPairCentre hL28 hK
  obtain ⟨c', D, hc'₀, hle, hsmall⟩ := hb.exists_small hc.one_le hc₀
  have hc₉ := hc.pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  refine ⟨min c' (c₉ / (10 * B₈)), by positivity, (min_le_left _ _).trans hle, ?_⟩
  intro C 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε hε h16 h5 V hV R
  have h₁ : min c' (c₉ / (10 * B₈)) ≤ c' := min_le_left _ _
  have h₂ : min c' (c₉ / (10 * B₈)) * (10 * B₈) ≤ c₉ :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨εp, εb, α, hprop, hεp, hεb, hα, hsum, hD⟩ := hsmall C h𝔫.L_eq h𝔫.eMc_le_mT hM₂
    (TransportRule.ofRetained C.toScales hr hG t) n ℓ P.toOperationParams X hX ε hε
    (h16.trans (by linarith)) (h5.trans (by linarith)) V hV
  have hfree := (hc.property C h𝔫.L_eq h𝔫.eMc_le_mT hM₂
    (TransportRule.ofRetained C.toScales hr hG t) n ℓ.ord_le hX.one_le _ _ hX.isFreeDataRegion V V
    (2 * ε) (GField.self_mem_extensions _ V) (hV.mono (by linarith)) (by nlinarith) (by
      have := hc.one_le
      nlinarith)).holomorphic
  have key := H C h𝔫.L_eq eMc h𝔫.eMc_le_mT hM₂ hMc t n ℓ.ord_le _ _ hX.isFreeDataRegion _ V εp εb α
    (2 * ε) _ hprop hεp hεb hα (hsum.trans hD) (by positivity) hfree R.perm
    (fun μ ↦ decide (R.sign μ = 1)) _ rfl
  rw [Label.IsBoxPairCentreAt, Label.boxPairCentreAt, h𝔫.cubeTest_eq, ht]
  exact key

end CoreLean.WilsonLoop
