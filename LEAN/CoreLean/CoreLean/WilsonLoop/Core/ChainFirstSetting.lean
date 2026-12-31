module

public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.ChainAtPair
public import CoreLean.WilsonLoop.Core.ChainDomains
public import CoreLean.WilsonLoop.Core.CollarFlow

/-!
# The setting of the first configuration of the chain

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:first-configuration`: the first
configuration of the chain is the minimiser of a link in the sense of `lem:chain-link`, for the new
sequence localised to the domain `Y₃`.  This file has what the proof takes from the setting: the
bounds of a link which follow from `lem:collar-flow` and `lem:chain-link` together, the boundary
bonds of a localised sequence, the cut-off function, and the position of the boxes.

## Main definitions and statements

* `LocalisedSetting.IsChainLink.unitNorm_le`: the bound of the field of a link which the Core states
  after `eq:link-bounds`.
* `LocalisedSetting.bondDecay`: the supremum `sup_c e^{-δ d'(x, c_-)}` over a set of bonds, with
  `LocalisedSetting.dataNorm_le_mul_bondDecay`.
* `DomainSeq.mem_boundaryBonds_localisedSetting`: the boundary bonds of `lem:chain-link` are the
  outer bonds of the localised sequence.
* `LocalisedSetting.exists_isBoundaryCutoff`: there is a cut-off `χ` as in `lem:chain-link`, for
  every setting.
* `Label.AreSmallOld.firstSetting`: the setting of the new sequence and the domain `Y₃`.
* `Label.AreSmallOld.mem_layerBonds_of_mem_bondsMeeting_box`: the bonds with an end in a box are
  inner bonds of the layer `n`.

## References

* Core, `prop:first-configuration`, `lem:collar-flow`, `lem:chain-link`, `eq:link-bounds`,
  `def:chain-pair`(iii), `lem:reduced-regions`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceIndex Blocks LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The bounds of a link -/

namespace LocalisedSetting

section Link

variable [NeZero N] {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {n : ℕ} {Y₀ : Finset (Site S.size)}
  {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {ν : FlowNumbers}

/-- **The bound of the field of a link** (Core, after `eq:link-bounds`): for the field `𝔶` of
`lem:collar-flow` at the form `𝒜` and the function `E` of `lem:chain-link`,
`N(𝔶; x) ≤ 2C_fl(n_𝔄(x) + n_{𝒜°}(x) + C_l n^∂_𝐇(x) + e_{E°}(x))`, and the increments of the first
differences of `𝔶` at `x` have the same bound (the first two bounds of `eq:flow`). -/
theorem IsChainLink.isFormBoundAt {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : SupportField G 𝔖.X}
    {Z : MinimiserCentre G S} {χ : Site S.size → ℝ} {t τ₀ s : ℝ} {J : LinkArgument N S}
    {A y : Form1 N S.size} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S}
    {υ g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J A E υ) (hCfl : 0 ≤ Cfl)
    (hfl : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ ⟨J.toFlowBase, A, E⟩ y g) {x : Site S.size}
    (hx : x ∈ 𝔖.Y) :
    𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig y x x
      (2 * Cfl * (𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation x +
        𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner x +
          Cl * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x +
            𝔖.dataNorm ν.rate J.exponent x)) := by
  refine (hfl.isFormBoundAt x hx).mono ?_
  have h₁ := h.weightedUnitNorm_le x hx
  have h₂ := h.dataNorm_le x hx
  calc _ ≤ Cfl * (2 * (𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation x +
        𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner x) +
        Cl * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x +
        (2 * 𝔖.dataNorm ν.rate J.exponent x +
          Cl * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x)) :=
        mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hCfl
    _ = _ := by ring

/-- The first of the two bounds of `IsChainLink.isFormBoundAt`. -/
theorem IsChainLink.unitNorm_le {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {U : SupportField G 𝔖.X}
    {Z : MinimiserCentre G S} {χ : Site S.size → ℝ} {t τ₀ s : ℝ} {J : LinkArgument N S}
    {A y : Form1 N S.size} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S}
    {υ g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (h : 𝔖.IsChainLink n Y₀ hr hG ν ϑcol ϑf ϑ Cl U Z χ τ₀ s J A E υ) (hCfl : 0 ≤ Cfl)
    (hfl : 𝔖.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ ⟨J.toFlowBase, A, E⟩ y g) {x : Site S.size}
    (hx : x ∈ 𝔖.Y) :
    unitNorm (U.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤
      2 * Cfl * (𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation x +
        𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner x +
          Cl * 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig J.outer x +
            𝔖.dataNorm ν.rate J.exponent x) :=
  (h.isFormBoundAt hCfl hfl hx).1

end Link

/-! ### The decay from a set of bonds -/

section Decay

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
  (𝔖 : LocalisedSetting he R he' R')

/-- **`sup_c e^{-δ d'(x, c_-)}`** (Core, `eq:first-configuration`), the supremum over a set `T` of
bonds of `T^{(n)}`. -/
def bondDecay (δ : ℝ) {n : ℕ} (hn : n ≤ S.k) (T : Finset (Fin 4 × Site (S.cellNum n)))
    (x : Site S.size) : ℝ :=
  sSup ((fun b ↦ Real.exp (-δ * 𝔖.D'.siteDist x ((S.cells n hn).centre b.2))) '' {b | b ∈ T})

variable {𝔖} {δ : ℝ} {n : ℕ} {hn : n ≤ S.k} {T : Finset (Fin 4 × Site (S.cellNum n))}
  {x : Site S.size}

/-- The supremum `sup_c e^{-δ d'(x, c_-)}` is not negative. -/
theorem bondDecay_nonneg : 0 ≤ 𝔖.bondDecay δ hn T x :=
  Real.sSup_nonneg <| by rintro _ ⟨b, -, rfl⟩; exact Real.exp_nonneg _

/-- The supremum `sup_c e^{-δ d'(x, c_-)}` is at least each of its terms. -/
theorem exp_le_bondDecay {b : Fin 4 × Site (S.cellNum n)} (hb : b ∈ T) :
    Real.exp (-δ * 𝔖.D'.siteDist x ((S.cells n hn).centre b.2)) ≤ 𝔖.bondDecay δ hn T x :=
  le_csSup (T.finite_toSet.image _).bddAbove
    ⟨b, hb, rfl⟩

/-- **A function on the layers which vanishes off a set `T` of bonds of `T^{(n)}`**, and is at most
`s` on `T`, has `e_E(x) ≤ s sup_{c ∈ T} e^{-δ d'(x, c_-)}` (Core, `prop:first-configuration`). -/
theorem dataNorm_le_mul_bondDecay {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) S} {s : ℝ}
    (hs : 0 ≤ s)
    (h : ∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
      E i b.1 b.2 = 0 ∨ ‖E i b.1 b.2‖ ≤ s ∧ ∃ h : i = n, h ▸ b ∈ T) :
    𝔖.dataNorm δ E x ≤ s * 𝔖.bondDecay δ hn T x := by
  refine (dataNorm_le_iff (mul_nonneg hs bondDecay_nonneg)).2 fun i hi b hb hbY ↦ ?_
  rcases h i hi b hb hbY with h₀ | ⟨h₀, rfl, hT⟩
  · rw [h₀, norm_zero, mul_zero]
    exact mul_nonneg hs bondDecay_nonneg
  · rw [mul_comm]
    exact mul_le_mul h₀ (exp_le_bondDecay hT) (Real.exp_nonneg _) hs

end Decay

/-! ### The cut-off at the boundary -/

section Cutoff

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  (𝔖 : LocalisedSetting he R he' R') {M₁ n : ℕ}

/-- **There is a cut-off as in `lem:chain-link`** (Core; `χ₃` of `def:chain-entries` is one, as the
proof of `prop:first-configuration` says), for `L ≥ 11` and `M_c ≥ L`: the function which decreases
from one to zero between the distances `2a_n` and `3a_n` from the boundary layer. -/
theorem exists_isBoundaryCutoff (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ e') (h1 : 1 ≤ e')
    (hn : n ≤ S.k) (Y : Finset (Site S.size)) : ∃ χ, 𝔖.IsBoundaryCutoff M₁ n Y χ := by
  have hLn : (0 : ℝ) < (S.L : ℝ) ^ n := by have := S.L_pos; positivity
  set T := Y \ minimalΩ S e' M₁ Y n n with hT
  set f : Site S.size → Site S.size → ℝ≥0 := fun y x ↦
    (min 1 (3 - (dinf x y : ℝ) / (S.L : ℝ) ^ n)).toNNReal with hf
  have hmono : ∀ {x x'}, dinf x x' ≤ 1 → (T.sup fun y ↦ f y x : ℝ≥0) ≤
      (T.sup fun y ↦ f y x' : ℝ≥0) + (1 / (S.L : ℝ≥0) ^ n) := fun {x x'} hxx ↦ by
    refine Finset.sup_le fun y hy ↦ le_trans ?_ (add_le_add_left
      (Finset.le_sup (f := fun y ↦ f y x') hy) _)
    rw [← NNReal.coe_le_coe]
    have h₂ : (dinf x' y : ℝ) ≤ 1 + dinf x y := by
      have := dinf_triangle x' x y
      rw [dinf_comm x' x] at this
      exact_mod_cast this.trans (Nat.add_le_add_right hxx _)
    have h₃ : (dinf x' y : ℝ) / (S.L : ℝ) ^ n ≤ 1 / (S.L : ℝ) ^ n + dinf x y / (S.L : ℝ) ^ n := by
      rw [← add_div]
      gcongr
    have h₄ : (0 : ℝ) ≤ 1 / (S.L : ℝ) ^ n := by positivity
    simp only [hf, Real.coe_toNNReal', NNReal.coe_add, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_pow, NNReal.coe_natCast]
    refine max_le ?_ (by positivity)
    refine le_trans ?_ (add_le_add_left (le_max_left _ _) _)
    rw [← min_add_add_right]
    exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))
  refine ⟨fun x ↦ (T.sup fun y ↦ f y x : ℝ≥0), fun x _ ↦ ⟨NNReal.coe_nonneg _, ?_⟩,
    fun x _ hx ↦ ?_, fun x _ hx ↦ ?_, fun b _ ↦ ?_⟩
  · refine NNReal.coe_le_one.2 (Finset.sup_le fun y _ ↦ ?_)
    exact Real.toNNReal_le_one.2 (min_le_left _ _)
  · obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 hx
    refine le_antisymm (NNReal.coe_le_one.2 (Finset.sup_le fun y _ ↦
      Real.toNNReal_le_one.2 (min_le_left _ _))) (NNReal.one_le_coe.2 (le_trans ?_
        (Finset.le_sup (f := fun y ↦ f y x) hy)))
    refine Real.one_le_toNNReal.2 (le_min le_rfl ?_)
    have : (dinf x y : ℝ) / (S.L : ℝ) ^ n ≤ 2 := by
      rw [div_le_iff₀ hLn]
      exact_mod_cast hxy
    linarith
  · refine NNReal.coe_eq_zero.2 (Finset.sup_eq_bot_iff _ _ |>.2 fun y hy ↦ ?_)
    refine Real.toNNReal_eq_zero.2 (min_le_iff.2 (Or.inr ?_))
    rw [sub_nonpos, le_div_iff₀ hLn]
    by_contra! hlt
    have hlt' : dinf x y < 3 * S.L ^ n := by exact_mod_cast hlt
    rw [hT, minimalΩ_of_le le_rfl, mem_sdiff] at hy
    obtain ⟨z, hz, hzy⟩ := exists_dinf_le_of_not_distGE fun h ↦
      hy.2 (mem_minimalDomain_of_distGE (by omega) h)
    refine hx (mem_siteNbhd.2 ⟨z, hz, (dinf_triangle x y z).trans ?_⟩)
    rw [dinf_comm] at hzy
    have h₁ := hzy.trans (minimalDepth_le_four_mul hL hM₁ n)
    have h₂ : 3 * S.L ^ n ≤ 2 * S.L ^ e' * S.L ^ n := by
      have : S.L ≤ S.L ^ e' := Nat.le_self_pow (by omega) _
      gcongr
      omega
    have h₃ : 6 * S.L ^ e' * S.L ^ n = 4 * S.L ^ e' * S.L ^ n + 2 * S.L ^ e' * S.L ^ n := by
      ring
    change _ ≤ 6 * S.L ^ e' * S.L ^ n
    omega
  · have h₁ := hmono (dinf_add_unit b.2 b.1)
    have h₂ := hmono ((dinf_comm _ _).trans_le (dinf_add_unit b.2 b.1))
    rw [← NNReal.coe_le_coe, NNReal.coe_add] at h₁ h₂
    have h₃ : (S.L : ℝ) ^ n * ((1 / (S.L : ℝ≥0) ^ n : ℝ≥0) : ℝ) = 1 := by
      push_cast
      exact mul_one_div_cancel hLn.ne'
    rw [← h₃]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) hLn.le

end Cutoff

end LocalisedSetting

/-! ### The boundary of a localised sequence -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {eMc M₁ : ℕ}
  {Y : Finset (Site S.size)} {heMc : eMc ≤ S.mT} {heMc_le : eMc ≤ e} {hR : 27 ≤ R} {n : ℕ}
  {hn : n ≤ S.k} {hD : D.Ω (n + 1) = ∅} {g : CubeGrid S.size} {hg : 2 * S.L ^ n ≤ g.side}

/-- **The boundary bonds are the outer bonds** (Core, before `prop:chain-domains` and
`lem:chain-link`): a bond of a layer of the localised sequence in `Y` which is not a bond of the
same layer of the given sequence has an end in `S_∂`. -/
theorem mem_boundaryBonds_localisedSetting (hL : 11 ≤ S.L) (hM₁ : M₁ ≤ S.L ^ eMc) {i : ℕ}
    {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hb : b ∈ (D.localisedSeq eMc M₁ Y heMc heMc_le hR n hn).layerBonds i hi)
    (hbY : b ∈ S.bondsWithin i hi Y) :
    b ∈ (D.localisedSetting eMc M₁ Y heMc heMc_le hR n hn hD g hg).boundaryBonds n Y i hi ↔
      b ∉ D.layerBonds i hi := by
  refine ⟨fun h ↦ (mem_sdiff.1 (mem_inter.1 h).1).2, fun h ↦ mem_inter.2
    ⟨mem_sdiff.2 ⟨hb, h⟩, ?_⟩⟩
  obtain ⟨y, hy, -, hyY⟩ := exists_end_mem_siteNbhd_of_notMem_layerBonds hL hM₁ hD hb h
  have hbY := Scales.mem_bondsWithin.1 hbY
  have hyY' : (S.cells i hi).centre y ∈ Y := by
    rcases hy with rfl | rfl
    exacts [hbY.1, hbY.2]
  have key : (S.cells i hi).centre y ∈
      (D.localisedSetting eMc M₁ Y heMc heMc_le hR n hn hD g hg).boundarySites n Y :=
    mem_inter.2 ⟨mem_inter.2 ⟨g.subset_enlargeSites 1 Y hyY', subset_siteNbhd Y 1 hyY'⟩,
      siteNbhd_mono subset_rfl (by gcongr; norm_num) hyY⟩
  rcases hy with rfl | rfl
  exacts [Scales.mem_bondsMeeting.2 (.inl key), Scales.mem_bondsMeeting.2 (.inr key)]

end DomainSeq

/-! ### The setting of the new sequence and the domain `Y₃` -/

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N}
  (h𝒳 : ℓ.AreSmallOld P 𝒳) (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (Y₃ : Finset (Site C.size))

include 𝔟 hL in
/-- `L² M_c a_n` is at most the side `M a_n` of the cubes of `π_n`. -/
theorem _root_.CoreLean.WilsonLoop.BoundaryParams.sq_mul_le_pi_side (hn : n ≤ C.k) :
    28 * 28 * C.L ^ 𝔟.eMc * C.L ^ n ≤ (C.pi n hn).side := by
  rw [CubeSystem.pi_side]
  refine Nat.mul_le_mul_right _ ?_
  calc _ ≤ C.L ^ 2 * C.L ^ 𝔟.eMc := by rw [sq]; gcongr
    _ = C.L ^ (𝔟.eMc + 2) := by ring
    _ ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos 𝔟.eMc_add_two_le

include 𝔟 hL in
theorem _root_.CoreLean.WilsonLoop.BoundaryParams.two_mul_le_pi_side (hn : n ≤ C.k) :
    2 * C.L ^ n ≤ (C.pi n hn).side := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) (𝔟.sq_mul_le_pi_side hL hn)
  have : 0 < C.L ^ 𝔟.eMc := pow_pos C.L_pos _
  omega

/-- **The setting of `sec:chain-estimates` for the new sequence and the domain `Y₃`** (Core,
`prop:first-configuration`): the localised sequence is `newSeqOn` (`firstSetting_D'`), and the
fields are given on `Y₃^∼`. -/
def firstSetting : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27 :=
  (h𝒳.chainNewSeq hL).localisedSetting 𝔟.eMc 𝔟.M₁ Y₃ 𝔟.heMc 𝔟.eMc_le_eM le_rfl n ℓ.ord_le
    chainNewSeq_Ω_succ (C.pi n ℓ.ord_le) (𝔟.two_mul_le_pi_side hL ℓ.ord_le)

/-- The given sequence of the first link is the new sequence. -/
theorem firstSetting_D : (h𝒳.firstSetting 𝔟 hL Y₃).D = h𝒳.chainNewSeq hL := rfl

/-- The localised sequence of the first link. -/
theorem firstSetting_D' : (h𝒳.firstSetting 𝔟 hL Y₃).D' = h𝒳.newSeqOn 𝔟 hL Y₃ := rfl

/-- The domain of the first link is `Y₃`. -/
theorem firstSetting_Y : (h𝒳.firstSetting 𝔟 hL Y₃).Y = Y₃ := rfl

/-- The region of the first link is `Y₃^∼`. -/
theorem firstSetting_X :
    (h𝒳.firstSetting 𝔟 hL Y₃).X = (C.pi n ℓ.ord_le).enlargeSites 1 Y₃ := rfl

variable {h𝒳 𝔟 hL}

/-- **A box lies in the domain `Ω_n` of the localised sequence** (Core, the proof of
`prop:first-configuration`: "in the layer `n` of the new sequence and of its localisation"), for a
component in the domain. -/
theorem treatedBox_subset_newSeqOn_Ω {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y) :
    ℓ.treatedBox P X ⊆ (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).Ω n := fun x hx ↦ by
  rw [newSeqOn, DomainSeq.localisedSeq_Ω_of_le le_rfl, mem_inter]
  refine ⟨h𝒳.unionSites_subset_chainNewSeq_Ω hL hX ((h𝒳 X hX).treatedBox_subset_unionSites hx),
    mem_minimalDomain_of_distGE (by
      have := 𝔟.eMc_add_two_le; have := C.eM_le_mT; have := ℓ.ord_le; change _ ≤ C.mT + C.k
      omega) ?_⟩
  have h₁ := (h𝒳 X hX).distGE_treatedBox_compl_inter_Z.symm
  refine h₁.mono ((minimalDepth_le_four_mul (S := C.toScales) (by omega)
    𝔟.M₁_le n).trans ?_) (compl_subset_compl.2 (inter_subset_right.trans
      (CubeGrid.unionSites_mono hXY))) (singleton_subset_iff.2 hx)
  have h₂ := 𝔟.sq_mul_le_pi_side hL ℓ.ord_le
  rw [CubeSystem.pi_side] at h₂
  calc 4 * C.L ^ 𝔟.eMc * C.L ^ n ≤ 28 * 28 * C.L ^ 𝔟.eMc * C.L ^ n := by gcongr; norm_num
    _ ≤ C.M * C.L ^ n := h₂
    _ ≤ _ := by omega

variable {Y₃} in
/-- The bonds of the layers of the new sequence localised to `Y₃` have an index at most `n`. -/
theorem le_of_mem_layerBonds_newSeqOn {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (h𝒳.newSeqOn 𝔟 hL Y₃).layerBonds i hi) : i ≤ n :=
  DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb

/-- **The bonds with an end in a box are inner bonds of the layer `n`** (Core, the proof of
`prop:first-configuration`), for a component in the domain. -/
theorem mem_layerBonds_of_mem_bondsMeeting_box {Y : Finset (C.pi n ℓ.ord_le).Idx}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi)
    (hbX : b ∈ C.bondsMeeting i hi (ℓ.treatedBox P X)) :
    i = n ∧ b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi := by
  have hsub := treatedBox_subset_newSeqOn_Ω (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) hX hXY
  have hin := le_of_mem_layerBonds_newSeqOn hb
  obtain rfl : i = n := by
    by_contra hne
    have hanti := (h𝒳.newSeqOn 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).Ω_anti
      (show i + 1 ≤ n by omega)
    have h := (DomainSeq.mem_layerBonds _).1 hb
    exact (Scales.mem_bondsMeeting.1 hbX).elim (fun h' ↦ h.2.1 (hanti (hsub h')))
      fun h' ↦ h.2.2 (hanti (hsub h'))
  have hΩ : (h𝒳.chainNewSeq hL).Ω (i + 1) = ∅ := chainNewSeq_Ω_succ
  refine ⟨rfl, (DomainSeq.mem_layerBonds _).2 ⟨(Scales.mem_bondsMeeting.1 hbX).imp
    (fun h ↦ DomainSeq.localisedSeq_Ω_subset _ (hsub h))
      fun h ↦ DomainSeq.localisedSeq_Ω_subset _ (hsub h), ?_, ?_⟩⟩ <;> simp [hΩ]

variable {Y₃} in
/-- **The boundary bonds are the outer bonds** (Core, `prop:chain-domains`(iii)), for the new
sequence localised to `Y₃` (`DomainSeq.mem_boundaryBonds_localisedSetting`). -/
theorem mem_boundaryBonds_firstSetting {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (h𝒳.newSeqOn 𝔟 hL Y₃).layerBonds i hi) (hbY : b ∈ C.bondsWithin i hi Y₃) :
    b ∈ (h𝒳.firstSetting 𝔟 hL Y₃).boundaryBonds n Y₃ i hi ↔
      b ∉ (h𝒳.chainNewSeq hL).layerBonds i hi :=
  DomainSeq.mem_boundaryBonds_localisedSetting ((by norm_num : 11 ≤ 28).trans hL) 𝔟.M₁_le hb hbY

end Label.AreSmallOld

end CoreLean.WilsonLoop
