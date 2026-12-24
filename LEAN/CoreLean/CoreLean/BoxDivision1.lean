module

public import CoreLean.BoxFunction6
public import CoreLean.DD1b

@[expose] public section

/-! # `lem:box-division`: the division of `F^Z` along the path over a partition of unity

BALABAN_CORE.tex (`959793639893`), proof of `lem:box-division`: "Let `C(t, 𝗍) ≔ e^{ia₀(t + Σ_□t_□ζ_□)𝓗_n}U_{n+1}` for real
`𝗍 = (t_□)` … Fix `t₀ ∈ [0, 1]` and a gauge `v` in which `C(t₀, 0)|_Z` is small. The averages `M^i(C(t, 𝗍)^v)(c)` are real
analytic in the parameters near `(t₀, 0)` … so their logarithms `iB_v(t, 𝗍)(c)` are real analytic with values in `i𝔤` and
norms below `2r` near `(t₀, 0)` … and `F_τ(C(t, 𝗍)|_Z)` is the holomorphic function `𝖥̃` at `B_v(t, 𝗍)` there, a real
analytic function of the parameters. Since `Σ_□ζ_□ = 1` …, the derivative of `F_τ(C(t, 0)|_Z)` with respect to `t` is the
sum of its derivatives with respect to the `t_□` at `𝗍 = 0`. Integrating over `[0, 1]` gives the right side of
`eq:box-division` as `F_τ(C(1, 0)|_Z) − F_τ(C(0, 0)|_Z)`. … The restriction of `C(t, 𝗍)` to `Z` does not depend on `t_□`
if `ζ_□` vanishes at the sites of `Z`."

The hypothesis is the conclusion of the first sentences of the proof: near each point `t·1` of the diagonal of the
parameters the configuration is small on `Z` in one gauge `v`, with data `B(x)` of class `C¹` in the parameters `x`
(`SmallFamily`). The core derives it from `prop:relative-average-order`(i) at `U_{n+1}` and from `lem:logarithm`; where
the lemma is applied the family is the function `B^Z(𝐀'_t + τδ𝐀)` of `lem:cube-terms`(ii), holomorphic by
`lem:box-data`(i). Then `F^Z(C(x)) = 𝖥̃(B(x))` near `t·1` (`boxF_eq`), a holomorphic function of a `C¹` function
(`boxF_contDiffAt`), and the interpolation of `path_division` applies (`config_path_division`). The number `F^Z(C)` depends on
`C` only through the bonds of `Z`, since the layer data at the retained bonds do (`supportSetting_restricted_data`,
`boxF_congr`).
* `config_path_division`, `liftLie_eq_projL`, `boxF_contDiffAt`, `boxF_congr`, `SmallFamily`, `box_division`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The division of the change of a function of the configurations along the path** over a partition of unity, for
a function whose composition with the path is of class `C¹` near the diagonal (as `path_division`). -/
theorem config_path_division (S : SeqDom) (F : Config N (SequenceAverages.N0 S) → ℂ) (U : Config N (SequenceAverages.N0 S))
    (H : Form1 N (SequenceAverages.N0 S)) {ι : Type*} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 S) → ℝ)
    (hζ : ∀ y, ∑ i, ζ i y = 1)
    (hsmooth : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 (fun x => F (expMul (aC S) (fldL S ζ H x) U)) (t • (1 : ι → ℝ))) :
    F (expMul (aC S) H U) - F U =
      ∑ i, ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ =>
        F (expMul (aC S) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y) U)) 0 := by
  classical
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (ι → ℝ) → ℂ, Ψ = fun x => F (expMul (aC S) (fldL S ζ H x) U) := ⟨_, rfl⟩
  have hdiag : ∀ t : ℝ, fldL S ζ H (t • (1 : ι → ℝ)) = (t : ℂ) • H := fun t => by
    funext μ y
    rw [fldL_apply]
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← Finset.mul_sum, hζ, mul_one]
  have hoff : ∀ (t r : ℝ) (i : ι), fldL S ζ H (t • (1 : ι → ℝ) + r • Pi.single i 1) =
      fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y := fun t r i => by
    funext μ y
    rw [fldL_apply]
    congr 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, add_mul, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hζ, mul_one]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; ring) (by simp)]
    simp
  have hsmooth' : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 Ψ (t • (1 : ι → ℝ)) := fun t ht => by
    rw [hΨ]; exact hsmooth t ht
  have hcs : Continuous (fun s : ℝ => s • (1 : ι → ℝ)) := continuous_id.smul continuous_const
  have hdiv := CubeDivision.cube_division_c Finset.univ Ψ (fun t => fderiv ℝ Ψ (t • (1 : ι → ℝ))) 1
    (fun i => Pi.single i 1) (Finset.univ_sum_single (fun _ => (1 : ℝ)))
    (fun t ht => ((hsmooth' t ht).differentiableAt one_ne_zero).hasFDerivAt)
    (fun t ht => (ContinuousAt.comp (f := fun s : ℝ => s • (1 : ι → ℝ)) (x := t)
      ((hsmooth' t ht).continuousAt_fderiv one_ne_zero) hcs.continuousAt).continuousWithinAt)
  have h1 : Ψ 1 = F (expMul (aC S) H U) := by
    have e := hdiag 1
    rw [one_smul, Complex.ofReal_one, one_smul] at e
    rw [hΨ]; beta_reduce; rw [e]
  have h0 : Ψ 0 = F U := by
    rw [hΨ]; beta_reduce; rw [map_zero, expMul_zero']
  rw [h1, h0] at hdiv
  rw [hdiv]
  refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun t _ => ?_
  rw [hΨ]
  simp only [hoff]

omit [NeZero N] in
/-- For `𝔤`-valued data, `liftLie` is the projection `projL`. -/
lemma liftLie_eq_projL (hG : G.LieInput) {ι : Type*} (B : ι → Mat) (hB : ∀ e, B e ∈ G.lie) :
    liftLie hG B hB = projL hG B := by
  funext e
  apply Subtype.ext
  have h := congrFun (liftL_projL hG (Z := B) fun e => G.lie_subset_lieC (hB e)) e
  exact h.symm

omit [NeZero N] in
/-- `‖projL B‖ = ‖B‖` for `𝔤^c`-valued data. -/
lemma norm_projL_of_mem (hG : G.LieInput) {ι : Type*} [Fintype ι] {B : ι → Mat} (hB : ∀ e, B e ∈ G.lieC) :
    ‖projL hG B‖ = ‖B‖ := by
  rw [← norm_liftL hG, liftL_projL hG hB]

/-- **`F^Z` along a family which is small in one gauge with data of class `C¹`** is of class `C¹`. -/
theorem boxF_contDiffAt {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {hj : j ≤ S.k} {rZ : ℝ} {Ft : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ}
    (hinv : InvReal Q Z j hj rZ Ft) (hFt : ∀ B, ‖B‖ < rZ → AnalyticAt ℂ Ft B)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Cf : E → Config N (SequenceAverages.N0 S)) (x₀ : E)
    (v : Site (SequenceAverages.N0 S) → Matˣ) (Bf : E → LBond (zoneT S Q Z j hj) → Mat)
    (hBf : ContDiffAt ℝ 1 Bf x₀) (hev : ∀ᶠ x in 𝓝 x₀, SmallInGauge Q Z j hj rZ (Cf x) v (Bf x)) :
    ContDiffAt ℝ 1 (fun x => boxF Q Z j hj rZ Ft (Cf x)) x₀ := by
  have hev2 : (fun x => boxF Q Z j hj rZ Ft (Cf x)) =ᶠ[𝓝 x₀] fun x => Ft (projL hG (Bf x)) := by
    filter_upwards [hev] with x hx
    rw [boxF_eq hinv hx, liftLie_eq_projL]
  have h₀ := hev.self_of_nhds
  have hn : ‖projL hG (Bf x₀)‖ < rZ := by
    rw [norm_projL_of_mem hG fun e => G.lie_subset_lieC (h₀.2.1 e)]; exact h₀.2.2.1
  have hg : AnalyticAt ℂ (fun B => Ft (projL hG B)) (Bf x₀) :=
    (hFt _ hn).comp_of_eq ((projL (ι := LBond (zoneT S Q Z j hj)) hG).analyticAt (Bf x₀)) rfl
  have hg' : ContDiffAt ℝ 1 (fun B => Ft (projL hG B)) (Bf x₀) :=
    (hg.contDiffAt.restrict_scalars ℝ).of_le le_top
  exact (hg'.comp x₀ hBf).congr_of_eventuallyEq hev2

/-- **`F^Z(C)` depends on `C` on the bonds of `Z` only.** -/
theorem boxF_congr {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {hj : j ≤ S.k} {rZ : ℝ} {Ft : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ} (hinv : InvReal Q Z j hj rZ Ft)
    (hcol : SupportCollar (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z)) (hRM : 2 * (zoneT S Q Z j hj).L ≤ (zoneT S Q Z j hj).R * (zoneT S Q Z j hj).L ^ (zoneT S Q Z j hj).mM)
    {C₁ C₂ : Config N (SequenceAverages.N0 S)}
    (h : ∀ b ∈ supportBondSet (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z), C₁ b.1 b.2 = C₂ b.1 b.2) :
    boxF Q Z j hj rZ Ft C₁ = boxF Q Z j hj rZ Ft C₂ := by
  classical
  have hd : ∀ v : Site (SequenceAverages.N0 S) → Matˣ,
      ∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)),
      layerData (zoneT S Q Z j hj) (Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj)) C₁ v) cb =
        layerData (zoneT S Q Z j hj) (Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj)) C₂ v) cb := by
    intro v cb hcb
    have hr : restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj)) C₁ v) =
        restrictSupport (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) (Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj)) C₂ v) := by
      funext b
      show (Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj)) C₁ v) b.val.1 b.val.2 =
        (Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj)) C₂ v) b.val.1 b.val.2
      simp only [Config.gauge]
      rw [h b.val b.prop]
    exact (supportSetting_restricted_data _ _ hcol hRM _ cb hcb).symm.trans
      ((congrArg (fun M => layerData (zoneT S Q Z j hj) (supportedConfigValue (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z) M) cb) hr).trans
        (supportSetting_restricted_data _ _ hcol hRM _ cb hcb))
  have hS : ∀ v B, SmallInGauge Q Z j hj rZ C₁ v B ↔ SmallInGauge Q Z j hj rZ C₂ v B := fun v B =>
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun cb hcb => (hd v cb hcb).symm.trans (h4 cb hcb)⟩,
      fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, fun cb hcb => (hd v cb hcb).trans (h4 cb hcb)⟩⟩
  by_cases hex : ∃ v B, SmallInGauge Q Z j hj rZ C₁ v B
  · obtain ⟨v, B, hs⟩ := hex
    rw [boxF_eq hinv hs, boxF_eq hinv ((hS v B).1 hs)]
  · have hex2 : ¬ ∃ v B, SmallInGauge Q Z j hj rZ C₂ v B := fun ⟨v, B, hs⟩ => hex ⟨v, B, (hS v B).2 hs⟩
    unfold boxF
    rw [dite_eq_right_of_eq_false (eq_false hex), dite_eq_right_of_eq_false (eq_false hex2)]

/-- **The configurations of the path are small on `Z`, near each point of the diagonal in one gauge, with data of class
`C¹` in the parameters.** -/
def SmallFamily {S : SeqDom} {hG : G.LieInput} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) (j : ℕ)
    (hj : j ≤ S.k) (rZ : ℝ) {ι : Type*} [Fintype ι] (C : (ι → ℝ) → Config N (SequenceAverages.N0 S)) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∃ v : Site (SequenceAverages.N0 S) → Matˣ, ∃ Bf : (ι → ℝ) → LBond (zoneT S Q Z j hj) → Mat,
    ContDiffAt ℝ 1 Bf (t • (1 : ι → ℝ)) ∧ ∀ᶠ x in 𝓝 (t • (1 : ι → ℝ)), SmallInGauge Q Z j hj rZ (C x) v (Bf x)

/-- **`lem:box-division`**, the division (see the module documentation): `F^Z(e^{ia₀H}U) − F^Z(U)` is the sum over the
partition of the integrals of the partial derivatives, and the term of an index whose function vanishes at the sites of
`Z` vanishes. -/
theorem box_division {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {hj : j ≤ S.k} {rZ : ℝ} {Ft : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ}
    (hinv : InvReal Q Z j hj rZ Ft) (hFt : ∀ B, ‖B‖ < rZ → AnalyticAt ℂ Ft B)
    (hcol : SupportCollar (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef ⁻¹' Z))
    (hRM : 2 * (zoneT S Q Z j hj).L ≤ (zoneT S Q Z j hj).R * (zoneT S Q Z j hj).L ^ (zoneT S Q Z j hj).mM)
    (U : Config N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S)) {ι : Type*} [Fintype ι]
    (ζ : ι → Site (SequenceAverages.N0 S) → ℝ) (hζ : ∀ y, ∑ i, ζ i y = 1)
    (hsmall : SmallFamily Q Z j hj rZ (fun x => expMul (aC S) (fldL S ζ H x) U)) :
    boxF Q Z j hj rZ Ft (expMul (aC S) H U) - boxF Q Z j hj rZ Ft U =
        ∑ i, ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ =>
          boxF Q Z j hj rZ Ft (expMul (aC S) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y) U)) 0 ∧
      ∀ i, (∀ y : Site (SequenceAverages.N0 S), (zoneT S Q Z j hj).ef y ∈ Z → ζ i y = 0) → ∀ t : ℝ,
        deriv (fun r : ℝ =>
          boxF Q Z j hj rZ Ft (expMul (aC S) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y) U)) 0 = 0 := by
  refine ⟨config_path_division S _ U H ζ hζ fun t ht => ?_, fun i hi t => ?_⟩
  · obtain ⟨v, Bf, hBf, hev⟩ := hsmall t ht
    exact boxF_contDiffAt hinv hFt _ _ v Bf hBf hev
  · have hc : (fun r : ℝ => boxF Q Z j hj rZ Ft (expMul (aC S) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y) U)) =
        fun _ => boxF Q Z j hj rZ Ft (expMul (aC S) (fun μ y => ((t + 0 * ζ i y : ℝ) : ℂ) • H μ y) U) := by
      funext r
      refine boxF_congr hinv hcol hRM fun b hb => ?_
      have hz : ζ i b.2 = 0 := hi b.2 hb.1
      show expU ((Complex.I * aC S) • (((t + r * ζ i b.2 : ℝ) : ℂ) • H b.1 b.2)) * U b.1 b.2 =
        expU ((Complex.I * aC S) • (((t + 0 * ζ i b.2 : ℝ) : ℂ) • H b.1 b.2)) * U b.1 b.2
      rw [hz, mul_zero, mul_zero]
    rw [hc, deriv_const]

end RetainedSmallField
end CoreLean

end
