module

public import CoreLean.DomainPair2
public import CoreLean.DomainPair4

@[expose] public section

/-! # `lem:domain-pair`(i): the plaquettes and the current of `U₀`

BALABAN_CORE.tex (`959793639893`), after `def:domain-pair`: "`U_{n+1,Y}(U; U) = U₀`, so that the condition (iv) of
Definition `def:pair-space` bounds" the plaquettes and the current of `U₀` on `Y^{∼−2}` by `α₀(a₀/a_{n+1})²` and
`α₀a_{n+1}^{−3}` (the first line of `eq:domain-pair-bounds`).

A chart `d` at `(U, 𝐔)` gives a chart at `(U, U)` with the same `U₀` (`chart_self`: the deviation of `U` from its own
data is `0`), whose configuration `𝐔^Y` is `U₀` and whose `w_0` is `id` (`chart_critical_self`, `chart_wB_self`). The
derived minimiser `U_{n+1,Y}(U; U)` is the configuration of a chart `c₀` at `(U, U)` (`derivedMinimiser_localised`), and
by `lem:layer-pair`(v) at `A' = 0` it is that of the chart built from `d`, that is `U₀`, on the bonds of `Y`; the
condition (iv) of `def:pair-space` for `m = n + 1`, `Z = Y` bounds it.
* `chart_self`, `domainPair_U0_bounds`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A chart at `(U, 𝐔)` gives a chart at `(U, U)` with the same `U₀`.** -/
theorem chart_self {hG : G.LieInput} {T : SeqDom} {P : DerivedConstants hG T.L} {hm : P.m₁ ≤ T.mM}
    {Y : Set (Tor (ellT T.L T.mT))}
    {U V : SupportedConfig (retainedBaseReblock T P.m₁ hm (retained_base_cells hm))
      (SeqDom.ef (retainedBaseReblock T P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
    (d : SupportChart hG T P hm Y U V) : ∃ d₀ : SupportChart hG T P hm Y U U, d₀.U₀ = d.U₀ := by
  have hdef : SupportDeviationDefined hG T P hm Y U U := fun c _ => by
    have h1 : supportDeviationMatrix hG T P hm Y U U c = 1 := by
      simp only [supportDeviationMatrix, supportData]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [h1, spectrum.one_eq]
    intro z hz
    rw [Set.mem_singleton_iff.1 hz]
    exact Complex.one_mem_slitPlane
  have hsmall : ‖supportDeviation hG T P hm Y U U‖ < P.C_d * d.ε₁ := by
    rw [supportDeviation_self, norm_zero]
    exact lt_of_le_of_lt (norm_nonneg _) d.small
  exact ⟨⟨d.ε₁, d.U₀, d.hΩ, d.D, d.F₀, d.nonneg, d.admissible, d.data_mem, d.data, hdef, hsmall, d.minimal, d.axial,
    d.move, d.continuation⟩, rfl⟩

/-- **The first line of `eq:domain-pair-bounds`** (see the module documentation). -/
theorem domainPair_U0_bounds (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ cdp : ℝ, 0 < cdp ∧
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
        hs ((plaq (supportedConfigValue TY Yf d.U₀) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) ∧
      (∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y)) μ →
        sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG (supportedConfigValue TY Yf d.U₀) μ x‖ ≤ α₀) := by
  classical
  obtain ⟨cdl, Cdl, hcdl, hCdl, hLP⟩ := layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cdl, hcdl, ?_⟩
  intro S n Q hSL hSame hϱ hn h27 hmc hM X Y hYX hY α₀ α₁ hα₀ hα₁ hsmall q Ux A'X hR SY TY Yf U V d
  obtain ⟨hUG, -, hPl, -, -⟩ := rep_layer_hyps S Q n hn hmc h27 hYX hα₀.le hR
  have hΩ2 : (univSeq S n hn).Ω (n + 2) = ∅ := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
  -- `lem:layer-pair` at `(U, U)`, `A' = 0`
  have hA0b : ∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf,
      b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Y ∩ (univSeq S n hn).Ω i)) →
      sp (univSeq S n hn).L (univSeq S n hn).k i * ‖(fun _ : supportBondSet TY Yf => (0 : Mat)) b‖ ≤ α₁ :=
    fun i _ b _ => by simp only [norm_zero, mul_zero]; exact hα₁.le
  obtain ⟨-, -, -, -, hV⟩ := hLP (univSeq S n hn) n (Q.toUniv n hn) hSL hSame hϱ hn hΩ2 h27 hmc hM
    Y hY Y (layerSupport_self (univSeq S n hn) Y) α₀ α₁ hα₀ hα₁ hsmall U U (fun _ => 0) hUG (fun _ => G.lie_subset_lieC G.zero_mem_lie) (supportMove_zero U).symm hPl hA0b
  -- the chart at `(U, U)` with `d.U₀`, and the chart of the derived minimiser
  obtain ⟨d₀, hd₀⟩ := chart_self d
  obtain ⟨c₀, hc₀⟩ := derivedMinimiser_localised S Q n hn hmc h27 Y (supportedConfigValue S (fineSet S X) Ux)
    (supportedConfigValue S (fineSet S X) Ux) ⟨d₀⟩
  set M₀ := derivedMinimiser S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le Y (supportedConfigValue S (fineSet S X) Ux)
    (supportedConfigValue S (fineSet S X) Ux) with hM₀def
  obtain ⟨hcd, -⟩ := hV U (fun _ => 0) hUG (fun _ => G.lie_subset_lieC G.zero_mem_lie) (supportMove_zero U).symm hPl hA0b d₀ c₀
  have hw₀ := chart_wB_self d₀
  have hcr₀ := chart_critical_self d₀
  have hUM : ∀ μ x, x ∈ bondsOf (fineSet S Y) μ →
      supportedConfigValue TY Yf d.U₀ μ x = (M₀.gauge fun _ => 1) μ x := fun μ x hx => by
    have h1 := hcd ⟨(μ, x), hx⟩
    have h2 : M₀ μ x = (c₀.critical.gauge c₀.wB) μ x := by rw [hc₀]
    have e2 := congrArg (fun t => c₀.wB x * t * (c₀.wB (x + unit _ μ))⁻¹) h1
    have e3 : M₀ μ x = c₀.wB x * ((c₀.wB x)⁻¹ * d₀.wB x * d₀.critical μ x *
        ((c₀.wB (x + unit (SequenceAverages.N0 S) μ))⁻¹ * d₀.wB (x + unit (SequenceAverages.N0 S) μ))⁻¹) *
        (c₀.wB (x + unit (SequenceAverages.N0 S) μ))⁻¹ := h2.trans e2
    rw [hw₀, hcr₀, hd₀] at e3
    show supportedConfigValue TY Yf d.U₀ μ x = 1 * M₀ μ x * (1 : Matˣ)⁻¹
    rw [e3]
    group
    rfl
  have hK : ∀ z : Site (SequenceAverages.N0 S),
      ‖(((fun _ => (1 : Matˣ)) z : Matˣ) : Mat)‖ * ‖((((fun _ => (1 : Matˣ)) z)⁻¹ : Matˣ) : Mat)‖ ≤ 1 := fun z => by
    simp
  have hmM : 1 ≤ S.mM := by
    by_contra h0
    have h0' : S.mM = 0 := by omega
    rw [h0', pow_zero] at hM
    have := Nat.one_le_pow Q.mc S.L S.Lpos
    nlinarith only [hM, this]
  obtain ⟨hDP, hDJ⟩ := gauge_bounds_tildeNeg_K hG S (n := n) (by omega) hmM Y (supportedConfigValue TY Yf d.U₀) M₀
    (fun _ => 1) (fun _ => Subgroup.one_mem _) hK hUM
  -- the condition (iv) of the pair space for `m = n + 1`, `Z = Y`
  have hY' : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1 - 1)) Y := by
    rw [Nat.add_sub_cancel]; exact hY
  obtain ⟨-, -, hWB⟩ := hR.derived (n + 1) (by omega) le_rfl hn Y hYX hY'
  obtain ⟨hMP, hMJ⟩ := hWB M₀ (Or.inr rfl)
  rw [Nat.add_sub_cancel] at hMP hMJ
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hdiv : sp S.L S.k (n + 1) / sp S.L S.k (n + 1) = 1 := div_self hspn.ne'
  refine ⟨fun μ ν x hμν hP => ?_, fun μ x hx => ?_⟩
  · obtain ⟨-, h1⟩ := hDP μ ν x hP
    have h2 := hMP μ ν x hμν hP
    rw [hdiv, one_mul] at h2
    rw [one_mul] at h1
    exact h1.trans h2
  · obtain ⟨-, h1⟩ := hDJ μ x hx
    have h2 := hMJ μ x hx
    rw [hdiv, one_mul] at h2
    rw [one_mul] at h1
    exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hspn.le 3)).trans h2

end RetainedSmallField
end CoreLean

end
