module

public import CoreLean.DomainPair2
public import CoreLean.DomainPair4

@[expose] public section

/-! # `lem:domain-pair`(i): the plaquettes and the current of `𝐔^Y`

BALABAN_CORE.tex (`959793639893`), proof of `lem:domain-pair`(i): "The plaquettes and the current of `𝐔^Y` are the
conjugates by `w_B(x)^{−1}` of those of `U_{n+1,Y}(𝐔; U) = (𝐔^Y)^{w_B}`, at the base point of the plaquette and at the
first end of the bond, by `eq:current-covariance`, and `‖w_B^{−1}‖‖w_B‖ ⩽ 1 + 3‖w_B − id‖`; so `eq:domain-pair-bounds` is
the condition (iv) of Definition `def:pair-space` for the order `n + 1` and the set `Y`".

For a chart `d` of the minimal sequence of `Y` (the localised sequence of `univSeq S n`) at the restriction of a
representative of `𝔘^c_{n+1}(X; α₀, α₁)` to `Y`: the derived minimiser `M = U_{n+1,Y}(𝐔; U)` is `c.critical.gauge c.wB`
for a chart `c` (`derivedMinimiser_localised`), and by `lem:layer-pair`(v) with the same real part
(`c.critical = d.critical.gauge (c.wB⁻¹d.wB)` on the bonds of `Y`) also `d.critical.gauge d.wB`; so
`d.critical = M.gauge w_B⁻¹` on the bonds of `Y`, and `gauge_bounds_tildeNeg_K` with
`‖w_B⁻¹‖‖w_B‖ ⩽ (1 + c)/(1 − c) ⩽ 1 + 4c`, `c = C_dlα₁ ⩽ 1/8` (`lem:layer-pair`(i)), gives the bounds of `𝐔^Y` on
`Y^{∼−2}` from those of `M`, the condition (iv) of `def:pair-space` (`DerivedBounds` with `m = n + 1`, `Z = Y`).
* `domainPair_critical_bounds`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A chart of `(U, V₁)` is `HEq` to a chart of `(U, V₂)` for `V₁ = V₂`, with the same `w_B`. -/
lemma chart_cast_exists {hG : G.LieInput} {T : SeqDom} {P : DerivedConstants hG T.L} {hm : P.m₁ ≤ T.mM}
    {Y : Set (Tor (ellT T.L T.mT))}
    {U V₁ V₂ : SupportedConfig (retainedBaseReblock T P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock T P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
    (h : V₁ = V₂) (d : SupportChart hG T P hm Y U V₁) :
    ∃ d' : SupportChart hG T P hm Y U V₂, d'.wB = d.wB := by
  subst h; exact ⟨d, rfl⟩

/-- **`eq:domain-pair-bounds` for `𝐔^Y`** (see the module documentation). -/
theorem domainPair_critical_bounds (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ cdp Cdp : ℝ, 0 < cdp ∧ 0 < Cdp ∧
    ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      (hn : n + 1 ≤ S.k) → (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (X Y : Set (Tor (ellT S.L S.mT))), Y ⊆ X → IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdp →
    ∀ (q : PairOn (N := N) S X) (Ux : SupportedConfig S (fineSet S X) N) (A'X : XBonds S X → Mat),
      PairSpaceRep Q (n + 1) X α₀ α₁ α₀ q Ux A'X →
    let SY := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    let U : SupportedConfig TY Yf N := restrictSupport TY Yf (supportedConfigValue S (fineSet S X) Ux)
    let V : SupportedConfig TY Yf N := restrictSupport TY Yf (pairConfig S q)
    ∀ d : SupportChart hG SY Q.P Q.m₁_le Y U V,
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y)) μ ν x →
        hs ((plaq d.critical μ ν x : Mat) - 1) ≤ (1 + Cdp * α₁) * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2)) ∧
      (∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y)) μ →
        sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG d.critical μ x‖ ≤ (1 + Cdp * α₁) * α₀) := by
  classical
  obtain ⟨cdl, Cdl, hcdl, hCdl, hLP⟩ := layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨cA, K, hcA, -, hVP⟩ := layerPair_v_pair G hG hGc hconn R₀ P₀ hP₀ (cax := 1) one_pos
  refine ⟨min cdl cA, 4 * Cdl, lt_min hcdl hcA, by positivity, ?_⟩
  intro S n Q hSL hSame hϱ hn h27 hmc hM X Y hYX hY α₀ α₁ hα₀ hα₁ hsmall q Ux A'X hR SY TY Yf U V d
  obtain ⟨hUG, hA'l, hPl, hA'b, hVeq⟩ := rep_layer_hyps S Q n hn hmc h27 hYX hα₀.le hR
  have hVeq' : V = supportMove U (fun b => formValue S X A'X b.val.1 b.val.2) :=
    funext fun b => (hVeq b).symm
  have hΩ2 : (univSeq S n hn).Ω (n + 2) = ∅ := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
  obtain ⟨⟨hNE, hI⟩, -, -, -, hV⟩ := hLP (univSeq S n hn) n (Q.toUniv n hn) hSL hSame hϱ hn hΩ2 h27 hmc hM
    Y hY Y (layerSupport_self (univSeq S n hn) Y) α₀ α₁ hα₀ hα₁ (hsmall.trans (min_le_left _ _)) U V (fun b => formValue S X A'X b.val.1 b.val.2) hUG hA'l
    hVeq' hPl hA'b
  obtain ⟨-, -, -, hw, hw8, -⟩ := hI d
  -- the derived minimiser is `c.critical.gauge c.wB`
  obtain ⟨c, hc⟩ := derivedMinimiser_localised S Q n hn hmc h27 Y (supportedConfigValue S (fineSet S X) Ux)
    (pairConfig S q) hNE
  set M := derivedMinimiser S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le Y (supportedConfigValue S (fineSet S X) Ux)
    (pairConfig S q) with hMdef
  -- chart independence: `d.critical = M.gauge w_B⁻¹` on the bonds of `Y`
  obtain ⟨hcd, -⟩ := hV U (fun b => formValue S X A'X b.val.1 b.val.2) hUG hA'l hVeq' hPl hA'b d c
  have hdM : ∀ μ x, x ∈ bondsOf (fineSet S Y) μ →
      d.critical μ x = (M.gauge fun z => (d.wB z)⁻¹) μ x := fun μ x hx => by
    have h1 := hcd ⟨(μ, x), hx⟩
    have h2 : M μ x = (c.critical.gauge c.wB) μ x := by rw [hc]
    have e2 := congrArg (fun t => c.wB x * t * (c.wB (x + unit _ μ))⁻¹) h1
    have e3 : M μ x = c.wB x * ((c.wB x)⁻¹ * d.wB x * d.critical μ x *
        ((c.wB (x + unit (SequenceAverages.N0 S) μ))⁻¹ * d.wB (x + unit (SequenceAverages.N0 S) μ))⁻¹) *
        (c.wB (x + unit (SequenceAverages.N0 S) μ))⁻¹ := h2.trans e2
    show d.critical μ x = (d.wB x)⁻¹ * M μ x * ((d.wB (x + unit (SequenceAverages.N0 S) μ))⁻¹)⁻¹
    rw [e3]
    group
  -- the constants
  obtain ⟨d', hd'⟩ := chart_cast_exists hVeq' d
  have hwc0 := ((hVP (univSeq S n hn) n (Q.toUniv n hn) hSL hSame hϱ hn h27 hmc hM Y hY Y (layerSupport_self (univSeq S n hn) Y) α₀ α₁ hα₀ hα₁
    (hsmall.trans (min_le_right _ _)) U (fun b => formValue S X A'X b.val.1 b.val.2) hUG hA'l hPl hA'b).1 d').2.1
  have hwc : ∀ z, d.wB z ∈ G.complexified := fun z => by
    convert hwc0 z using 1
    exact (congrFun hd' z).symm
  -- `‖w_B⁻¹‖‖w_B‖ ⩽ 1 + 4C_dlα₁`
  set ε := Cdl * α₁ with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε < 1 := by linarith only [hw8]
  have hK : ∀ z, ‖(((d.wB z)⁻¹ : Matˣ) : Mat)‖ * ‖((((d.wB z)⁻¹)⁻¹ : Matˣ) : Mat)‖ ≤ 1 + 4 * Cdl * α₁ := fun z => by
    rw [inv_inv]
    have h1 := RetainedSmallField.norm_inv_le_of_sub hε1 (hw z)
    have h2 := RetainedSmallField.norm_le_one_add_of_sub (hw z)
    have h3 : (1 - ε)⁻¹ * (1 + ε) ≤ 1 + 4 * ε := by
      rw [inv_mul_le_iff₀ (by linarith only [hε1])]
      nlinarith only [hε0, hw8]
    have h4 : 0 ≤ ‖(((d.wB z)⁻¹ : Matˣ) : Mat)‖ := norm_nonneg _
    calc ‖(((d.wB z)⁻¹ : Matˣ) : Mat)‖ * ‖((d.wB z : Matˣ) : Mat)‖ ≤ (1 - ε)⁻¹ * (1 + ε) :=
          mul_le_mul h1 h2 (norm_nonneg _) (inv_nonneg.2 (by linarith only [hε1]))
      _ ≤ 1 + 4 * ε := h3
      _ = 1 + 4 * Cdl * α₁ := by rw [hεdef]; ring
  have hgc : ∀ z, (d.wB z)⁻¹ ∈ G.complexified := fun z => Subgroup.inv_mem _ (hwc z)
  have hmM : 1 ≤ S.mM := by
    by_contra h0
    have h0' : S.mM = 0 := by omega
    rw [h0', pow_zero] at hM
    have := Nat.one_le_pow Q.mc S.L S.Lpos
    nlinarith only [hM, this]
  obtain ⟨hDP, hDJ⟩ := gauge_bounds_tildeNeg_K hG S (n := n) (by omega) hmM Y d.critical M
    (fun z => (d.wB z)⁻¹) hgc hK hdM
  -- the condition (iv) of the pair space for `m = n + 1`, `Z = Y`
  have hY' : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1 - 1)) Y := by
    rw [Nat.add_sub_cancel]; exact hY
  obtain ⟨-, -, hWB⟩ := hR.derived (n + 1) (by omega) le_rfl hn Y hYX hY'
  obtain ⟨hMP, hMJ⟩ := hWB M (Or.inl rfl)
  rw [Nat.add_sub_cancel] at hMP hMJ
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hdiv : sp S.L S.k (n + 1) / sp S.L S.k (n + 1) = 1 := div_self hspn.ne'
  have hK0 : 0 ≤ 1 + 4 * Cdl * α₁ := by positivity
  refine ⟨fun μ ν x hμν hP => ?_, fun μ x hx => ?_⟩
  · obtain ⟨-, h1⟩ := hDP μ ν x hP
    have h2 := hMP μ ν x hμν hP
    rw [hdiv, one_mul] at h2
    calc hs ((plaq d.critical μ ν x : Mat) - 1) ≤ (1 + 4 * Cdl * α₁) * hs ((plaq M μ ν x : Mat) - 1) := h1
      _ ≤ (1 + 4 * Cdl * α₁) * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) := mul_le_mul_of_nonneg_left h2 hK0
      _ = (1 + 4 * Cdl * α₁) * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) := rfl
  · obtain ⟨-, h1⟩ := hDJ μ x hx
    have h2 := hMJ μ x hx
    rw [hdiv, one_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hspn.le 3)
    have h4 : sp S.L S.k (n + 1) ^ 3 * ((1 + 4 * Cdl * α₁) * ‖current (aC S) hG M μ x‖) ≤ (1 + 4 * Cdl * α₁) * α₀ := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h2 hK0
    exact h3.trans h4

end RetainedSmallField
end CoreLean

end
