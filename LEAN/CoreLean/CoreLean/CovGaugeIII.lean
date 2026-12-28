module

public import CoreLean.CubeBlockClause
public import CoreLean.CubeGaugeParts
public import CoreLean.CovGaugeCharts
public import CoreLean.CovGaugeChain

@[expose] public section

/-! # `lem:covariant-gauge`, CVG3: the part (iii)

Proof of `lem:covariant-gauge`(iii), first sentence: "if `𝐔₀ = 𝐔^g` with `g = id` on the determining set, then the mean
transports of the averages of `𝐔₀` along a chain are `g(x_{l+1})M^l(𝐔)_m(x_{l+1}, x_l)g(x_l)^{−1}`, and they are `id`;
so `g = T_𝐔`, and `𝐔^Θ = (𝐔^{T_𝐔})^w = 𝐔₀^w = e^{ia₀𝔥}` on the bonds of `□₀`."

Let `x` be a fine site and `Δ(p)` its determining block in `T_□`. If `p` is of the scale `0` the block is its point and
`g(x) = id = T_𝐔(x)`. Otherwise the block lies in `□₀` (`block_subset_cube0`), and on its bonds `𝐔^g` agrees with
`𝐔₀`. The averages of `𝐔` lie in the charts of the mean on the block (`cube_pair_charts`), those of `𝐔₀`, hence those of
`𝐔^g`, as well (`cube_rep_charts`, `meanChart_block_congr`); the mean transports of the averages of `𝐔₀`, hence of `𝐔^g`,
are `id`, since `𝐔₀` is axial (`cubeDerived_axial`, `averaged_transport_congr_on_determining_block`). The recursion then
gives `g(x) = W(y, x)` (`gaugeRep_eq_blockChainTransport_C`), the transport of the reblocked sequence being that of the
minimal sequence (`derived_blockChainTransport_eq`): `cube_gauge_eq_transport`. With `Θ = wg` the transform `𝐔^Θ` is
`(𝐔^g)^w`, which is `𝐔₀^w = e^{ia₀𝔥}` on the bonds of `□₀` (`gauge_gauge`, `CubeGauge.gauge_eq`): `cube_theta_gauge`.
* `cube_gauge_eq_transport`, `cube_theta_gauge`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **A transformation of a representative into the derived minimiser which fixes the determining set is `T_𝐔`.** -/
theorem cube_gauge_eq_transport (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ q U A' (g' : Site (SequenceAverages.N0 S) → Matˣ),
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      (∀ y : BPt (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)), g' (crd S 0 y.val.2) = 1) →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        cubeDerived Q n hn k q U μ x = (pairConfig S q).gauge g' μ x) →
      ∀ x, g' x = blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (pairConfig S q) x := by
  obtain ⟨c₁, hc₁, hCh⟩ := cube_rep_charts G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₂, hc₂, hDR⟩ := cube_derived_rep G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₃, hc₃, hPC⟩ := cube_pair_charts G hG hGc R₀ P₀ hP₀
  refine ⟨min c₁ (min c₂ c₃), lt_min hc₁ (lt_min hc₂ hc₃), ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM h10 n hn k α₀ α₁ hα₀ hα₁ hsm q U A' g' hq hfix hgauge x
  have hcc₁ : c₁₁ ≤ c₁ := hc₁₁₀.trans (min_le_left _ _)
  have hcc₂ : c₁₁ ≤ c₂ := hc₁₁₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcc₃ : c₁₁ ≤ c₃ := hc₁₁₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [← derived_blockChainTransport_eq S Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)]
  let T := cubeT S Q n hn k
  let p : BPt T := determiningBlockOfFine T x
  have hcentre : g' (crd T 0 p.val.2) = 1 := hfix p
  rcases Nat.eq_zero_or_pos p.val.1 with h0 | hpos
  · -- a block of the scale `0` is its point: the hypotheses on the scales `j < 0` are void
    have h0' : (determiningBlockOfFine T x).val.1 = 0 := h0
    refine gaugeRep_eq_blockChainTransport_C T (pairConfig S q) g' x (fun j hj => ?_) (fun j hj => ?_)
      (fun j hj => ?_) hcentre <;> exact absurd hj (by omega)
  -- a block of the scale `≥ 1`, which lies in `□₀`
  have hSize : ∀ i < p.val.1, 4 * hS T + 2 ≤ nn (hS T) T.mT T.k i := fun i hi =>
    (by omega : 4 * hS T + 2 ≤ 4 * hS T + 4).trans
      (RetainedInteriorAveragesStep.level_size T (hi.trans_le p.property.1))
  obtain ⟨hD, hBl⟩ := hDR c₁₁ hc₁₁ hcc₂ S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm q U A' hq
  have hAx := cubeDerived_axial Q n hn k q U hD hBl
  obtain ⟨cc⟩ := cube_chart_nonempty hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM n hn k
  have hChD := hCh c₁₁ hc₁₁ hcc₁ S Q hSL hSame hϱ hM h10 n hn k cc hα₀ hα₁ hsm q U A' hq p hpos
  have hag : AgreesOnDeterminingBlock T p 0 (cubeDerived (S := S) Q n hn k q U) ((pairConfig S q).gauge g') :=
    fun μ z hz hz' => hgauge μ z ⟨block_subset_cube0 Q hn k p hpos hz, block_subset_cube0 Q hn k p hpos hz'⟩
  have hag' : AgreesOnDeterminingBlock T p 0 ((pairConfig S q).gauge g') (cubeDerived (S := S) Q n hn k q U) :=
    fun μ z h1 h2 => (hag μ z h1 h2).symm
  refine gaugeRep_eq_blockChainTransport_C T (pairConfig S q) g' x
    (hPC c₁₁ hc₁₁ hcc₃ S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm q U A' hq p hpos)
    (fun j hj z hz => meanChart_block_congr T p hag hj z hz (hChD j hj z hz)) (fun j hj z hz y => ?_) hcentre
  exact (averaged_transport_congr_on_determining_block T .mean p hSize hag' hj z hz y).trans (hAx p j hj z hz y)

/-- **`lem:covariant-gauge`(iii)**, first sentence: `𝐔^Θ = e^{ia₀𝔥}` on the bonds of `□₀`. -/
theorem cube_theta_gauge (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ {xb : Site (SequenceAverages.N0 S)} (g : CubeGauge Q n hn k α₀ α₁ xb) q U A'
      (g' : Site (SequenceAverages.N0 S) → Matˣ),
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      (∀ y : BPt (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)), g' (crd S 0 y.val.2) = 1) →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        cubeDerived Q n hn k q U μ x = (pairConfig S q).gauge g' μ x) →
      ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S q).gauge (cubeTheta g q U A') μ x = expU ((Complex.I * aC S) • g.h q U A' μ x) := by
  obtain ⟨c₀, hc₀, hE⟩ := cube_gauge_eq_transport G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, hc₀, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM h10 n hn k α₀ α₁ hα₀ hα₁ hsm xb g q U A' g' hq hfix hgauge μ x hx
  have hT := hE c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM h10 n hn k hα₀ hα₁ hsm q U A' g' hq hfix hgauge
  have hΘ : cubeTheta g q U A' = fun z => g.w q U A' z * g' z := funext fun z => by
    rw [hT z]; rfl
  rw [hΘ, ← gauge_gauge, ← g.gauge_eq q U A' hq μ x hx]
  show g.w q U A' x * ((pairConfig S q).gauge g') μ x * _ = g.w q U A' x * cubeDerived Q n hn k q U μ x * _
  rw [hgauge μ x hx]

end RetainedSmallField
end CoreLean

end
