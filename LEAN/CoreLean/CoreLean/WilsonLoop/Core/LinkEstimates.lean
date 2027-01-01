module

public import CoreLean.WilsonLoop.Core.FlowStateBase
public import CoreLean.WilsonLoop.Core.LinkExponent

/-!
# The estimates of a link

The form `𝒜`, the function `E`, and the function `υ` of `lem:chain-link` satisfy the bounds `eq:link-bounds`, and `(W₀, 𝒜, E)` satisfies the hypotheses
of `lem:collar-flow`.  The bound of `E` at a bond contains the norms `N(𝐇; ·)` in the blocks of the bond and in the blocks of the given sequence at its ends only.
These sites are at a weighted distance of at most `8L²` from the first end of the bond, so that the bound holds for the suprema with the weights.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_isChainLink_of_link`: all conclusions of `lem:chain-link` at one argument from the last one, `eq:link`.

## References

* Core `lem:chain-link`, `eq:link-bounds`, `lem:distance`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open AverageHolo Blocks SmallFieldBlocks SequenceIndex LatticeKappa Transports

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- A term of the supremum `n^T` bounds the norm at a site of `T`. -/
theorem unitNorm_le_exp_mul_unitNormOn [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {T : Finset (Site S.size)} {δ D₀ : ℝ} (hδ : 0 ≤ δ)
    {U : Config N S.size} {c : Form1 N S.size} {x w : Site S.size} (hw : w ∈ T) (hD : 𝔖.D'.siteDist x w ≤ D₀) :
    unitNorm U c (𝔖.D.spacingAt w) w ≤ Real.exp (δ * D₀) * 𝔖.unitNormOn T δ U c x := by
  have h₁ := (unitNormOn_le_iff (𝔖 := 𝔖) (T := T) (δ := δ) (U := U) (c := c) (x := x) unitNormOn_nonneg).1 le_rfl w hw
  have h₂ : 1 ≤ Real.exp (δ * D₀) * Real.exp (-δ * 𝔖.D'.siteDist x w) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left hD hδ]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (unitNorm_nonneg (U := U) (c := c) (x := w) (𝔖.D.spacingAt_pos w).le)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (δ * D₀)).le
  rw [one_mul, mul_assoc] at h₃
  exact h₃.trans h₄

/-- **The sites read by `E` at a bond of both layers are near its first end** (Core, `lem:distance`(i)): within `2L^i` in the `ℓ^∞`-distance. -/
theorem dinf_le_of_near_layerBond {𝔖 : LocalisedSetting he R he' R'} {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hbD : b ∈ 𝔖.D.layerBonds i hi) {w : Site S.size} (hw : w ∈ S.bondCells hi b ∨
      bc 𝔖.D.toDomSeq w = bc 𝔖.D.toDomSeq ((S.cells i hi).centre b.2) ∨
        bc 𝔖.D.toDomSeq w = bc 𝔖.D.toDomSeq ((S.cells i hi).centre (b.2 + unit _ b.1))) :
    dinf ((S.cells i hi).centre b.2) w ≤ 2 * S.L ^ i := by
  have hnext : dinf ((S.cells i hi).centre b.2) ((S.cells i hi).centre (b.2 + unit _ b.1)) ≤ S.L ^ i :=
    ((S.cells i hi).dinf_centre_add_unit_le b.2 b.1).trans_eq (Scales.cells_side i hi)
  have hcell {y : Site (S.cellNum i)} (h : (S.cells i hi).cubeOf w = y) : dinf ((S.cells i hi).centre y) w ≤ S.L ^ i := by
    have h₁ := DomainSeq.two_mul_dinf_centre_cubeOf_lt (S := S) hi w
    rw [h, dinf_comm] at h₁
    omega
  have hblock {y : Site S.size} (hy : 𝔖.D.toDomSeq.sc y ≤ i) (h : bc 𝔖.D.toDomSeq w = bc 𝔖.D.toDomSeq y) : dinf y w ≤ S.L ^ i := by
    have hsc : 𝔖.D.toDomSeq.sc w = 𝔖.D.toDomSeq.sc y := by rw [← sc_bc 𝔖.D.toDomSeq w, h, sc_bc]
    have h₁ := DomainSeq.two_mul_dinf_centre_cubeOf_lt (S := S) (𝔖.D.toDomSeq.sc_le w) w
    have h₂ := DomainSeq.two_mul_dinf_centre_cubeOf_lt (S := S) (𝔖.D.toDomSeq.sc_le y) y
    rw [← 𝔖.D.bc_toDomSeq_eq_centre_cubeOf w, h, hsc] at h₁
    rw [← 𝔖.D.bc_toDomSeq_eq_centre_cubeOf y] at h₂
    have h₃ := dinf_triangle y (bc 𝔖.D.toDomSeq y) w
    rw [dinf_comm (bc 𝔖.D.toDomSeq y) w] at h₃
    have h₄ := Nat.pow_le_pow_right S.L_pos hy
    omega
  have hL := 𝔖.D.mem_layerBonds.1 hbD
  rcases hw with hw | hw | hw
  · rcases S.mem_bondCells.1 hw with h | h
    · exact (hcell h).trans (Nat.le_mul_of_pos_left _ two_pos)
    · have h₁ := dinf_triangle ((S.cells i hi).centre b.2) ((S.cells i hi).centre (b.2 + unit _ b.1)) w
      have h₂ := hcell h
      omega
  · exact (hblock (𝔖.D.sc_le_of_notMem hL.2.1) hw).trans (Nat.le_mul_of_pos_left _ two_pos)
  · have h₁ := dinf_triangle ((S.cells i hi).centre b.2) ((S.cells i hi).centre (b.2 + unit _ b.1)) w
    have h₂ := hblock (𝔖.D.sc_le_of_notMem hL.2.2) hw
    omega

/-- The hypotheses of `lem:chain-link` contain those of its estimates. -/
theorem IsLinkArgument.isLinkInput [NeZero N] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {n : ℕ} {Y₀ : Finset (Site S.size)} {hG : G.LieInput} {ν : FlowNumbers}
    {t τ₀ s : ℝ} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {J : LinkArgument N S} (hU : IsReferenceField 𝔖 hG t U)
    (h : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s J) : 𝔖.IsLinkInput n Y₀ hG ν.βd t τ₀ s U J := by
  obtain ⟨s₁, s₂, hs, h₁, h₂, -⟩ := h.exists_le
  have hw (z : Site S.size) (hz : z ∈ 𝔖.Y) : unitNorm (U.extend 1).toConfig J.fluctuation (𝔖.D.spacingAt z) z ≤ s ∧
      unitNorm (U.extend 1).toConfig J.inner (𝔖.D.spacingAt z) z ≤ s := by
    have k₀ := h₁ z hz
    have k₁ := unitNorm_le_weightedUnitNorm (𝔖 := 𝔖) (δ := ν.rate) (U := (U.extend 1).toConfig) (A := J.fluctuation) hz
    have k₂ := unitNorm_le_weightedUnitNorm (𝔖 := 𝔖) (δ := ν.rate) (U := (U.extend 1).toConfig) (A := J.inner) hz
    have k₃ : 0 ≤ 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer z := unitNormOn_nonneg
    have k₄ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation z := weightedUnitNorm_nonneg
    have k₅ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner z := weightedUnitNorm_nonneg
    constructor <;> linarith only [hs, h₂, k₀, k₁, k₂, k₃, k₄, k₅]
  exact ⟨hU, h.isFlowBase.isBaseRep, h.fluctuation_mem, h.inner_mem, h.outer_mem, h.inner_eq_zero, fun z hz ↦ (hw z hz).1, fun z hz ↦ (hw z hz).2,
    fun b hb ↦ (mul_le_mul_of_nonneg_left (by linarith only [norm_nonneg (J.form b.1 b.2)]) (S.spacing_pos 0).le).trans (h.norm_le b hb)⟩

/-- **The conclusions of `lem:chain-link` at one argument follow from `eq:link`**, which may be proved with the size of `𝒜` and `E`, the form `𝖣^*(c) = e^{iE(c)}M^i(e^{ia₀𝒜}W₀)(c)` of the data, and the size of `υ` (Core, the proof of `lem:chain-link`, "The transformation of the move" and "The form of the data"): there are
`ρ > 0` and `C > 0`, depending on `G` and `L` only, such that the form `𝒜`, the function `E`, and the function `υ` satisfy `eq:link-bounds` and the hypotheses of `lem:collar-flow`, if
`e^{8L²δ}ϑ ≤ ρ`, `C_l ≥ Ce^{8L²δ}` and `(6 + C_l)ϑ ≤ ϑ_col`, with the rate `δ`. -/
theorem exists_isChainLink_of_link [NeZero N] [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
        {𝔖 : LocalisedSetting he R he' R'}, S.L = L → 11 ≤ S.L → 2 ≤ S.mT → 2 * S.L ≤ R * S.L ^ e →
        (2 * S.L + 1) * S.L ≤ R' * S.L ^ e' →
      ∀ {M₁ n : ℕ} {Y₀ : Finset (Site S.size)} {χ : Site S.size → ℝ}, 𝔖.IsLinkGeometry M₁ n Y₀ →
        𝔖.IsBoundaryCutoff M₁ n Y₀ χ → 𝔖.D.Ω (n + 1) = ∅ → (∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X) →
        (∀ x ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq x ∈ 𝔖.Y) →
      ∀ {ν : FlowNumbers} {ϑcol ϑf ϑ Cl : ℝ}, 0 ≤ ν.rate → Real.exp (ν.rate * (8 * (L : ℝ) ^ 2)) * ϑ ≤ ρ →
        C * Real.exp (ν.rate * (8 * (L : ℝ) ^ 2)) ≤ Cl → (6 + Cl) * ϑ ≤ ϑcol →
      ∀ {t τ₀ s : ℝ} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {J : LinkArgument N S}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ ϑ → τ₀ ≤ ϑ → s ≤ ϑ →
        𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s J →
        (𝔖.IsFlowSource (G := G) ν.rate ((6 + Cl) * ϑ) U (linkMove χ J) (𝔖.linkExponent n Y₀ χ J) →
          (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
            (𝔖.linkData n Y₀ J).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ J z)⁻¹) i b.1 b.2 =
              FlowArgument.data ⟨J.toFlowBase, linkMove χ J, 𝔖.linkExponent n Y₀ χ J⟩ i b.1 b.2) →
          (∀ x ∈ 𝔖.Y, ∃ l ∈ G.lieC, ‖l‖ ≤ C * (Real.exp (ν.rate * (8 * (L : ℝ) ^ 2)) * ϑ) ∧
            𝔖.linkDataFactor n Y₀ J (bc 𝔖.D'.toDomSeq x) = expU (Complex.I • l)) →
          ∀ (h₀ w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (Z' : MinimiserCentre G S) (V : ComplexData N S) (s₃ : ℝ),
          𝔖.IsLinkCentre hr hG ν ϑf U h₀ Z' →
          (∀ x ∈ 𝔖.Y, w (bc 𝔖.D'.toDomSeq x) ∈ G.complexified ∧
            ‖(w (bc 𝔖.D'.toDomSeq x) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ s₃) → s + s₃ ≤ ϑ →
          (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
            V i b.1 b.2 = (𝔖.linkData n Y₀ J).transform (fun y ↦ w y * h₀ y) i b.1 b.2) →
          𝔖.D'.IsMinimiserAtDefined hG 𝔖.Y ν.a₀v Z' V ∧
          ∀ (y : Form1 N S.size) (g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
            EqOnBondsIn 𝔖.Y ((𝔖.D'.minimiserAt hG 𝔖.Y Z (FlowArgument.data ⟨J.toFlowBase, linkMove χ J, 𝔖.linkExponent n Y₀ χ J⟩)).gauge g)
              (expMul (S.spacing 0 : ℂ) y J.config) →
            EqOnBondsIn 𝔖.Y (𝔖.D'.minimiserAt hG 𝔖.Y Z' V)
              ((expMul (S.spacing 0 : ℂ) y J.config).gauge fun x ↦
                w (bc 𝔖.D'.toDomSeq x) * h₀ (bc 𝔖.D'.toDomSeq x) * 𝔖.linkDataFactor n Y₀ J (bc 𝔖.D'.toDomSeq x) * (g x)⁻¹)) →
        𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J (linkMove χ J) (𝔖.linkExponent n Y₀ χ J) (𝔖.linkDataFactor n Y₀ J) := by
  obtain ⟨ρ₁, C₁, hρ₁, hρ₁', hC₁, hυ⟩ := exists_linkDataFactor_eq_expU (N := N) (G := G) hG L
  obtain ⟨ρ₂, C₂, hρ₂, hρ₂', hC₂, hE⟩ := exists_linkExponent_bound (N := N) (G := G) hr hG L
  obtain ⟨ρ, hρ, hρa, hρb, hρc⟩ : ∃ ρ > 0, ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ C₁ * ρ ≤ 1 := by
    refine ⟨min (min ρ₁ ρ₂) (1 / C₁), by positivity, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ hC₁).1 (min_le_right _ _)
  refine ⟨ρ, 4 + 2 * C₁ + C₂, hρ, by positivity, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL h11 hmT hRM hRM' M₁ n Y₀ χ hgeo hχ hΩ hX hbc ν ϑcol ϑf ϑ Cl hδ hϑ hCl hϑcol t τ₀ s U Z J hU ht htϑ hτ hs hJ hlink
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.exp (ν.rate * (8 * (L : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hL₁ : (1 : ℝ) ≤ S.L := Nat.one_le_cast.2 S.L_pos
  have hκ₁ : 1 ≤ κ := by rw [hκ, Real.one_le_exp_iff]; positivity
  rw [← hκ] at hϑ hCl hlink
  have hϑ₀ : 0 ≤ ϑ := ht.trans htϑ
  have hϑρ : ϑ ≤ ρ := (le_mul_of_one_le_left hϑ₀ hκ₁).trans hϑ
  have hCκ : 0 ≤ C₁ * κ ∧ 0 ≤ C₂ * κ := ⟨by positivity, by positivity⟩
  have hCl₁ : 4 + 2 * C₁ + C₂ * κ ≤ Cl := by
    have h₁ : 4 + 2 * C₁ ≤ (4 + 2 * C₁) * κ := le_mul_of_one_le_right (by positivity) hκ₁
    linarith only [h₁, hCl]
  have hCl₀ : 0 ≤ Cl := by linarith only [hCl₁, hCκ.2, hC₁]
  have hIn := hJ.isLinkInput hU
  obtain ⟨s₁, s₂, hs₁₂, h₁, hs₂, h₂⟩ := hJ.exists_le
  have hs₁ : s₁ ≤ ϑ := by linarith only [hs₁₂, hs₂, hs]
  have hs₂' (x : Site S.size) (hx : x ∈ 𝔖.Y) : s₂ ≤ ϑ := by
    have k₀ := h₁ x hx
    have k₃ : 0 ≤ 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x := unitNormOn_nonneg
    have k₄ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation x := weightedUnitNorm_nonneg
    have k₅ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner x := weightedUnitNorm_nonneg
    linarith only [k₀, k₃, k₄, k₅, hs₁₂, hs]
  have h1024 : ϑ ≤ 1 / 4096 := hϑρ.trans (hρb.trans hρ₂')
  have hn (x : Site S.size) : 0 ≤ 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x := unitNormOn_nonneg
  have hnY (x : Site S.size) (hx : x ∈ 𝔖.Y) : 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x ≤ ϑ := by
    have k₀ := h₁ x hx
    have k₄ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation x := weightedUnitNorm_nonneg
    have k₅ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner x := weightedUnitNorm_nonneg
    linarith only [k₀, k₄, k₅, hs₁]
  have hRM₁ : 2 * S.L ≤ R' * S.L ^ e' := (Nat.mul_le_mul_right S.L (by have := S.L_pos; omega : 2 ≤ 2 * S.L + 1)).trans hRM'
  have hsq : 4 * (1 : ℝ) * S.L ≤ 8 * (L : ℝ) ^ 2 := by
    rw [← hSL, sq]
    have k₁ := mul_le_mul_of_nonneg_right hL₁ (zero_le_one.trans hL₁)
    linarith only [k₁, hL₁]
  -- the norm of `𝐇` at the sites of `S_∂`
  have hH (w : Site S.size) (hw : w ∈ 𝔖.boundarySites n Y₀) : unitNorm (U.extend 1).toConfig J.outer (𝔖.D.spacingAt w) w ≤ κ * ϑ := by
    obtain ⟨p, hp, hwp⟩ := mem_siteNbhd.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hw).1).2
    have hdist : 𝔖.D'.siteDist p w ≤ 8 * (L : ℝ) ^ 2 := by
      have k₁ := 𝔖.D'.siteDist_le_of_dinf_le (c := 1) (x := p) (y := w) hRM₁ (by
        rw [dinf_comm, one_mul]; exact hwp.trans (Nat.one_le_pow _ _ S.L_pos))
      rw [Nat.cast_one] at k₁
      exact k₁.trans hsq
    have k₂ := unitNorm_le_exp_mul_unitNormOn (𝔖 := 𝔖) (U := (U.extend 1).toConfig) (c := J.outer) hδ hw hdist
    rw [← hκ] at k₂
    exact k₂.trans (mul_le_mul_of_nonneg_left (hnY p hp) (zero_le_one.trans hκ₁))
  have hsmallB (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      S.spacing 0 * (‖(χ b.2 : ℂ) • J.outer b.1 b.2‖ + ‖J.inner b.1 b.2‖ + ‖J.fluctuation b.1 b.2‖) ≤ s := by
    have k₁ := norm_cutoff_smul_le (hχ.mem_Icc b.2 (mem_bondsIn.1 hb).1) (J.outer b.1 b.2)
    exact (mul_le_mul_of_nonneg_left (by linarith only [k₁]) (S.spacing_pos 0).le).trans (hIn.norm_le b hb)
  have hs' : s ≤ 1 / 1024 := by linarith only [hs, h1024]
  -- the factors at the points of the determining set
  have hfac (x : Site S.size) (hx : x ∈ 𝔖.Y) (m : ℝ) (hm : 0 ≤ m) (hm' : ∀ w ∈ 𝔖.boundarySites n Y₀,
      bc 𝔖.D.toDomSeq w = bc 𝔖.D.toDomSeq (bc 𝔖.D'.toDomSeq x) → unitNorm (U.extend 1).toConfig J.outer (𝔖.D.spacingAt w) w ≤ m) :
      ∃ l ∈ G.lieC, ‖l‖ ≤ C₁ * min m (κ * ϑ) ∧ 𝔖.linkDataFactor n Y₀ J (bc 𝔖.D'.toDomSeq x) = expU (Complex.I • l) :=
    hυ (𝔖 := 𝔖) hSL h11 hmT hRM hgeo hIn ht (htϑ.trans (hϑρ.trans hρa)) (hs.trans (hϑρ.trans hρa)) (hτ.trans (hϑρ.trans hρa))
      (le_min hm (mul_nonneg (zero_le_one.trans hκ₁) hϑ₀)) ((min_le_right _ _).trans (hϑ.trans hρa)) (hbc x hx)
      fun w hw hwx ↦ le_min (hm' w hw hwx) (hH w hw)
  -- the function `E` on all bonds
  have hEall (i : ℕ) (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ 𝔖.D'.layerBonds i hi) (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) :
      𝔖.linkExponent n Y₀ χ J i b.1 b.2 ∈ G.lieC ∧ (b ∉ 𝔖.D.layerBonds i hi → 𝔖.linkExponent n Y₀ χ J i b.1 b.2 = 0) ∧
      (b ∉ S.bondsMeeting i hi (𝔖.boundarySites n Y₀) → 𝔖.linkExponent n Y₀ χ J i b.1 b.2 = J.exponent i b.1 b.2) ∧
      (𝔖.linkData n Y₀ J).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ J z)⁻¹) i b.1 b.2 =
        FlowArgument.data ⟨J.toFlowBase, linkMove χ J, 𝔖.linkExponent n Y₀ χ J⟩ i b.1 b.2 ∧
      ∀ x, ‖𝔖.linkExponent n Y₀ χ J i b.1 b.2‖ ≤ ‖J.exponent i b.1 b.2‖ + C₂ * (κ *
        (Real.exp (ν.rate * 𝔖.D'.siteDist x ((S.cells i hi).centre b.2)) * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x)) := by
    have hbY' := (Scales.mem_bondsWithin.1 hbY).1
    have hEs : ‖J.exponent i b.1 b.2‖ ≤ ϑ := (h₂ i hi b hb hbY).trans (hs₂' _ hbY')
    have hlog : ‖J.exponent i b.1 b.2‖ < Real.log 2 := by
      have k₁ := Real.log_two_gt_d9
      linarith only [k₁, hEs, h1024]
    have hpos (x : Site S.size) : 0 ≤ C₂ * (κ * (Real.exp (ν.rate * 𝔖.D'.siteDist x ((S.cells i hi).centre b.2)) *
        𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x)) :=
      mul_nonneg hC₂.le (mul_nonneg (zero_le_one.trans hκ₁) (mul_nonneg (Real.exp_pos _).le (hn x)))
    by_cases hbS : b ∈ S.bondsMeeting i hi (𝔖.boundarySites n Y₀)
    · by_cases hbD : b ∈ 𝔖.D.layerBonds i hi
      · have hnear (w : Site S.size) (hw : w ∈ S.bondCells hi b ∨ bc 𝔖.D.toDomSeq w = bc 𝔖.D.toDomSeq ((S.cells i hi).centre b.2) ∨
            bc 𝔖.D.toDomSeq w = bc 𝔖.D.toDomSeq ((S.cells i hi).centre (b.2 + unit _ b.1))) :
            𝔖.D'.siteDist ((S.cells i hi).centre b.2) w ≤ 8 * (L : ℝ) ^ 2 := by
          have hmeet : b ∈ S.bondsMeeting i hi (𝔖.D'.Ω i) := by
            rw [DomainSeq.layerBonds_eq_sdiff] at hb
            exact (Finset.mem_sdiff.1 hb).1
          have hpred : i - 1 ≤ 𝔖.D'.toDomSeq.sc ((S.cells i hi).centre b.2) := (𝔖.D'.toDomSeq.mem_iff _ _).1
            (𝔖.D'.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM₁ hi hmeet (S.centre_mem_bondCells_left hi b))
          have hpow : S.L ^ i ≤ S.L * S.L ^ 𝔖.D'.toDomSeq.sc ((S.cells i hi).centre b.2) := by
            rw [← pow_succ']
            exact Nat.pow_le_pow_right S.L_pos (by omega)
          have k₁ := 𝔖.D'.siteDist_le_of_dinf_le (c := 2 * S.L) (x := (S.cells i hi).centre b.2) (y := w) hRM' (by
            have k₂ := dinf_le_of_near_layerBond hbD hw
            rw [mul_assoc]
            omega)
          refine k₁.trans_eq ?_
          rw [Nat.cast_mul, Nat.cast_ofNat, ← hSL]
          ring
        have hbound (x : Site S.size) := hE (𝔖 := 𝔖) hSL h11 hmT hRM hgeo hχ hΩ hX hIn ht (htϑ.trans (hϑρ.trans hρb)) (hs.trans (hϑρ.trans hρb))
          (hτ.trans (hϑρ.trans hρb)) (m := min (κ * (Real.exp (ν.rate * 𝔖.D'.siteDist x ((S.cells i hi).centre b.2)) *
            𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x)) (κ * ϑ))
          (le_min (mul_nonneg (zero_le_one.trans hκ₁) (mul_nonneg (Real.exp_pos _).le (hn x))) (mul_nonneg (zero_le_one.trans hκ₁) hϑ₀))
          ((min_le_right _ _).trans (hϑ.trans hρb)) hb hbD hbY (hJ.exponent_mem i hi b hb hbY) (hEs.trans (hϑρ.trans hρb)) fun w hw hwb ↦ by
            refine le_min ?_ (hH w hw)
            have k₁ := unitNorm_le_exp_mul_unitNormOn (𝔖 := 𝔖) (U := (U.extend 1).toConfig) (c := J.outer) hδ hw
              ((𝔖.D'.siteDist_triangle x ((S.cells i hi).centre b.2) w).trans (add_le_add_right (hnear w hwb) _))
            rw [mul_add, Real.exp_add, ← hκ] at k₁
            refine k₁.trans_eq ?_
            ring
        obtain ⟨b₀, -⟩ : ∃ b₀ : Site S.size, b₀ = (S.cells i hi).centre b.2 := ⟨_, rfl⟩
        exact ⟨(hbound b₀).1, fun h ↦ absurd hbD h, fun h ↦ absurd hbS h, (hbound b₀).2.2, fun x ↦ (hbound x).2.1.trans
          (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hC₂.le) _)⟩
      · obtain ⟨hz₁, hz⟩ := hgeo.transform_eq_of_mem_boundaryBonds hχ hIn hs' (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hb, hbD⟩, hbS⟩) hbY
        have hdat : (𝔖.linkData n Y₀ J).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ J z)⁻¹) i b.1 b.2 =
            FlowArgument.data ⟨J.toFlowBase, linkMove χ J, 𝔖.linkExponent n Y₀ χ J⟩ i b.1 b.2 := hz₁.trans (by
          change _ = expU (Complex.I • 𝔖.linkExponent n Y₀ χ J i b.1 b.2) * _
          rw [hz, smul_zero, expU_zero, one_mul])
        rw [hz]
        exact ⟨(G.lieCSubmodule hG).zero_mem, fun _ ↦ rfl, fun h ↦ absurd hbS h, hdat, fun x ↦ by
          rw [norm_zero]; exact add_nonneg (norm_nonneg _) (hpos x)⟩
    · obtain ⟨hz₁, hz⟩ := hgeo.transform_eq_of_notMem_bondsMeeting hχ hIn hs' hb hbY hbS hlog
      have hdat : (𝔖.linkData n Y₀ J).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ J z)⁻¹) i b.1 b.2 =
          FlowArgument.data ⟨J.toFlowBase, linkMove χ J, 𝔖.linkExponent n Y₀ χ J⟩ i b.1 b.2 := hz₁.trans (by
        change _ = expU (Complex.I • 𝔖.linkExponent n Y₀ χ J i b.1 b.2) * _
        rw [hz])
      rw [hz]
      exact ⟨hJ.exponent_mem i hi b hb hbY, fun h ↦ hJ.exponent_eq_zero i hi b hb hbY h, fun _ ↦ rfl, hdat, fun x ↦ le_add_of_nonneg_right (hpos x)⟩
  -- the two weighted bounds
  have hw₁ (x : Site S.size) : 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig (linkMove χ J) x ≤
      2 * (𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation x + 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner x) +
        4 * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x :=
    weightedUnitNorm_linkMove_le (𝔖 := 𝔖) (s := ϑ) hχ hΩ hX hRM₁ (U.extend 1).isGField_toConfig hδ (by
      have k₁ : Real.exp (4 * S.L * ν.rate) ≤ κ := by
        rw [hκ, Real.exp_le_exp]
        have k₂ := mul_le_mul_of_nonneg_left hsq hδ
        linarith only [k₂]
      exact (mul_le_mul_of_nonneg_right k₁ hϑ₀).trans (hϑ.trans (hρb.trans (hρ₂'.trans (by norm_num)))))
      (fun y hy ↦ (h₁ y hy).trans hs₁) x
  have hw₂ (x : Site S.size) : 𝔖.dataNorm ν.rate (𝔖.linkExponent n Y₀ χ J) x ≤ 2 * 𝔖.dataNorm ν.rate J.exponent x +
      Cl * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x := by
    have hd₀ : 0 ≤ 𝔖.dataNorm ν.rate J.exponent x := dataNorm_nonneg
    refine (dataNorm_le_iff (add_nonneg (mul_nonneg zero_le_two hd₀) (mul_nonneg hCl₀ (hn x)))).2 fun i hi b hb hbY ↦ ?_
    have k₁ := mul_le_mul_of_nonneg_left ((hEall i hi b hb hbY).2.2.2.2 x) (Real.exp_pos (-ν.rate * 𝔖.D'.siteDist x ((S.cells i hi).centre b.2))).le
    have k₂ := (dataNorm_le_iff (𝔖 := 𝔖) (δ := ν.rate) (E := J.exponent) hd₀).1 le_rfl i hi b hb hbY
    have k₃ : Real.exp (-ν.rate * 𝔖.D'.siteDist x ((S.cells i hi).centre b.2)) * Real.exp (ν.rate * 𝔖.D'.siteDist x ((S.cells i hi).centre b.2)) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have k₄ : Real.exp (-ν.rate * 𝔖.D'.siteDist x ((S.cells i hi).centre b.2)) * (C₂ * (κ *
        (Real.exp (ν.rate * 𝔖.D'.siteDist x ((S.cells i hi).centre b.2)) * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x))) =
        C₂ * κ * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x := by
      linear_combination (C₂ * κ * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x) * k₃
    have k₅ := mul_le_mul_of_nonneg_right (show C₂ * κ ≤ Cl by linarith only [hCl₁, hC₁]) (hn x)
    rw [mul_add, k₄] at k₁
    linarith only [k₁, k₂, k₅, hd₀]
  have hsrc : 𝔖.IsFlowSource (G := G) ν.rate ((6 + Cl) * ϑ) U (linkMove χ J) (𝔖.linkExponent n Y₀ χ J) := {
    move_mem := fun b hb ↦ linkMove_mem_lieC hG (hJ.outer_mem b hb) (hJ.inner_mem b hb) (hJ.fluctuation_mem b hb) ((hsmallB b hb).trans hs')
    exponent_mem := fun i hi b hb hbY ↦ (hEall i hi b hb hbY).1
    exponent_eq_zero := fun i hi b hb hbY hlt ↦ (hEall i hi b hb hbY).2.1 fun hbD ↦ by
      obtain ⟨y, hy, hlt⟩ := hlt
      have hmeet : b ∈ S.bondsMeeting i hi (𝔖.D'.Ω i) := by
        rw [DomainSeq.layerBonds_eq_sdiff] at hb
        exact (Finset.mem_sdiff.1 hb).1
      have hyc : (S.cells i hi).centre y ∈ S.bondCells hi b := by
        rcases hy with rfl | rfl
        · exact S.centre_mem_bondCells_left hi b
        · exact S.centre_mem_bondCells_right hi b
      have hpred : i - 1 ≤ 𝔖.D'.toDomSeq.sc ((S.cells i hi).centre y) := (𝔖.D'.toDomSeq.mem_iff _ _).1
        (𝔖.D'.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM₁ hi hmeet hyc)
      have hle : 𝔖.D.toDomSeq.sc ((S.cells i hi).centre y) ≤ i := by
        have k₁ := 𝔖.D.mem_layerBonds.1 hbD
        rcases hy with rfl | rfl
        · exact 𝔖.D.sc_le_of_notMem k₁.2.1
        · exact 𝔖.D.sc_le_of_notMem k₁.2.2
      have k₂ : 𝔖.D.spacingAt ((S.cells i hi).centre y) ≤ S.L * 𝔖.D'.spacingAt ((S.cells i hi).centre y) := by
        change S.spacing _ ≤ S.L * S.spacing _
        rw [← S.spacing_succ]
        exact S.spacing_monotone (by omega)
      have hL₀ : (0 : ℝ) < S.L := zero_lt_one.trans_le hL₁
      rw [inv_mul_eq_div, lt_div_iff₀ hL₀] at hlt
      linarith only [hlt, k₂]
    norm_le := fun x hx ↦ by
      have k₀ := h₁ x hx
      have k₁ := hw₁ x
      have k₂ := hw₂ x
      have k₃ : 𝔖.dataNorm ν.rate J.exponent x ≤ s₂ := (dataNorm_le_iff hs₂).2 fun i hi b hb hbY ↦
        (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by
          rw [neg_mul, neg_nonpos]; exact mul_nonneg hδ (𝔖.D'.siteDist_nonneg _ _)))).trans (h₂ i hi b hb hbY)
      have k₄ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation x := weightedUnitNorm_nonneg
      have k₅ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner x := weightedUnitNorm_nonneg
      have k₆ := mul_le_mul_of_nonneg_left (hnY x hx) hCl₀
      linarith only [k₀, k₁, k₂, k₃, k₄, k₅, k₆, hn x, hs₁₂, hs, hϑ₀, hs₁, hs₂] }
  exact {
    isFlowArgument := {
      isFlowBase := hJ.isFlowBase
      isFlowSource := ⟨hsrc.move_mem, hsrc.exponent_mem, hsrc.exponent_eq_zero, fun x hx ↦ (hsrc.norm_le x hx).trans hϑcol⟩
      le := hτ.trans ((le_mul_of_one_le_left hϑ₀ (by linarith only [hCl₀])).trans hϑcol)
      norm_le := fun b hb ↦ by
        have k₁ := mul_norm_linkMove_le (χ := χ) (J := J) (μ := b.1) (x := b.2) ((hsmallB b hb).trans hs')
        have k₂ := hsmallB b hb
        have k₃ := hJ.norm_le b hb
        have k₄ : S.spacing 0 * ‖J.form b.1 b.2‖ ≤ s := (mul_le_mul_of_nonneg_left (by
          linarith only [norm_nonneg (J.fluctuation b.1 b.2), norm_nonneg (J.inner b.1 b.2), norm_nonneg (J.outer b.1 b.2)])
            (S.spacing_pos 0).le).trans k₃
        have k₅ := mul_nonneg hCl₀ hϑ₀
        change S.spacing 0 * (‖J.form b.1 b.2‖ + ‖linkMove χ J b.1 b.2‖) ≤ ϑcol
        linarith only [k₁, k₂, k₄, k₅, hs, hϑcol, hϑ₀] }
    expU_move := fun b hb ↦ expU_linkMove ((hsmallB b hb).trans hs')
    norm_move_le := fun b hb ↦ mul_norm_linkMove_le ((hsmallB b hb).trans hs')
    weightedUnitNorm_le := fun x _ ↦ (hw₁ x).trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (by linarith only [hCl₁, hCκ.2, hC₁]) (hn x)) _)
    dataNorm_le := fun x _ ↦ hw₂ x
    exponent_eq := fun i hi b hb hbY hbS ↦ (hEall i hi b hb hbY).2.2.1 hbS
    factor_mem := fun x hx ↦ by
      obtain ⟨l, hl, -, hle⟩ := hfac x hx (κ * ϑ) (mul_nonneg (zero_le_one.trans hκ₁) hϑ₀) fun w hw _ ↦ hH w hw
      rw [hle]
      exact expU_mem_complexified hG hl
    factor_eq_one := fun x _ h ↦ linkDataFactor_eq_one h
    norm_factor_sub_one_le := fun x hx m hm ↦ by
      have hterm (w : Site S.size) (hw : w ∈ 𝔖.X) (hwx : bc 𝔖.D.toDomSeq w = bc 𝔖.D.toDomSeq (bc 𝔖.D'.toDomSeq x)) :
          0 ≤ m ∧ unitNorm (U.extend 1).toConfig J.outer (𝔖.D.spacingAt w) w ≤ m := by
        have k₁ := hm w hw hwx
        have k₂ : 0 ≤ unitNorm (U.extend 1).toConfig J.outer (𝔖.D.spacingAt w) w := unitNorm_nonneg (𝔖.D.spacingAt_pos w).le
        have k₃ : 0 ≤ unitNorm (U.extend 1).toConfig J.fluctuation (𝔖.D.spacingAt w) w := unitNorm_nonneg (𝔖.D.spacingAt_pos w).le
        have k₄ : 0 ≤ unitNorm (U.extend 1).toConfig J.form (𝔖.D.spacingAt w) w := unitNorm_nonneg (𝔖.D.spacingAt_pos w).le
        constructor <;> linarith only [k₁, k₂, k₃, k₄]
      have hm₀ := (hterm _ (𝔖.Y_subset_X (hbc x hx)) rfl).1
      obtain ⟨l, -, hln, hle⟩ := hfac x hx m hm₀ fun w hw hwx ↦ (hterm w (Finset.mem_inter.1 (Finset.mem_inter.1 hw).1).1 hwx).2
      have k₁ : ‖l‖ ≤ C₁ * m := hln.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC₁.le)
      have k₂ : ‖l‖ ≤ 1 := (hln.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hϑ) hC₁.le)).trans hρc
      have k₃ := mul_le_mul_of_nonneg_right (show 2 * C₁ ≤ Cl by linarith only [hCl₁, hCκ.2]) hm₀
      rw [hle]
      exact (norm_expU_I_smul_sub_one_le_two_mul k₂).trans (by linarith only [k₁, k₃])
    link := hlink hsrc (fun i hi b hb hbY ↦ (hEall i hi b hb hbY).2.2.2.1) fun x hx ↦ by
      obtain ⟨l, hl, hln, hle⟩ := hfac x hx (κ * ϑ) (mul_nonneg (zero_le_one.trans hκ₁) hϑ₀) fun w hw _ ↦ hH w hw
      exact ⟨l, hl, (hln.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁.le)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hC₁, hC₂]) (mul_nonneg (zero_le_one.trans hκ₁) hϑ₀)), hle⟩ }

end CoreLean.WilsonLoop.LocalisedSetting

end

end
