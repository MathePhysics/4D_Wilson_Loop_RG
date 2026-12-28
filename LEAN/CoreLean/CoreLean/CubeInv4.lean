module

public import CoreLean.CubeBlockClause
public import CoreLean.CubeGaugeParts
public import CoreLean.CovariantGaugeStatement
public import CoreLean.DT4b
public import CoreLean.CovGaugeCharts
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! # `lem:cube-terms`(v): the gauge of the cube under complex gauge transformations

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-terms`(v): "By Definition `def:cube-gauge`(iii) and the last
statement of Proposition `prop:cube-gauge`, the gauge of the cube at the second representative is `(cwū^{−1}, Ad_c𝔥)`
… The averages and their mean transports are covariant under the complex gauge transformations at which they are defined
(Lemma `lem:average`(iii) and Definition `def:transports`), so that, as in the proof of Lemma `lem:covariant-gauge`(ii),
the transports of Definition `def:covariant-gauge` at `𝐔^u` are `u(y)T_𝐔(x)u(x)^{−1}`. Hence `Θ' = cΘu^{−1}`."

* `chainTransport_gauge_block_C`, `blockChainTransport_gauge_C`: `W_{F^u}(y, x) = ū(x)W_F(y, x)u(x)^{−1}` for a complex
  `u`, where the averages of `F` and of `F^u` lie in the charts of the mean at the points of the determining block of
  `x` (`block_gauge_child_C`, which holds for complex `u` under the charts).
* `cube_transport_gauge_C`: at two representatives `q` and `q^u` the charts are those of `cube_pair_charts`, carried to
  `𝐔(q)^u` by `meanChart_block_congr` (the configurations agree on the bonds of `□₀`, which contain the block); the
  transports read the bonds of `□₀` only (`derived_blockChainTransport_local`).
* `cube_theta_cov_C`: `Θ(q^u)(x) = u(x_□)Θ(q)(x)u(x)^{−1}` at the sites of `□₀` (with `CubeGauge.cov` and the block
  clause `ū = u(y)`, `cube_block_clause`), the complex form of `cube_theta_cov`.
* `chainTransport_gauge_block_C`, `blockChainTransport_gauge_C`, `cube_transport_gauge_C`, `cube_theta_cov_C`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative
  RetainedInteriorParentChain RetainedChainTransport BlockPaths

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- **The chain transports of `F^u` along a block, complex `u`**, given the charts at `F` and `F^u`. -/
theorem chainTransport_gauge_block_C (S : SeqDom) (F : Cfg[S]) (u : Fine[S] → GLN) (p : BPt S)
    (hCh : BlockCharts S p F) (hChu : BlockCharts S p (F.gauge u)) (x : Fine[S])
    (hx : levelPoint S 0 x ∈ S.Δy p.val) :
    ∀ r (hr : 0 + r ≤ p.val.1),
      chainTransport S .mean (F.gauge u) 0 x r (hr.trans p.property.1) =
        u (liftSite[S] (0 + r) (chainSite S 0 x r)) * chainTransport S .mean F 0 x r (hr.trans p.property.1) *
          (u x)⁻¹ := by
  intro r
  induction r with
  | zero =>
    intro _
    show (1 : GLN) = u x * 1 * (u x)⁻¹
    rw [mul_one, mul_inv_cancel]
  | succ r ih =>
    intro hr
    have hlt : 0 + r < p.val.1 := by omega
    have hjk : 0 + r < S.k := hlt.trans_le p.property.1
    have hz : levelPoint S (0 + r) (chainSite S 0 x r) ∈ S.Δy p.val := chainSite_mem_block S p 0 x hx r hlt.le
    have hpar := parent_mem_determining_block S p hlt _ hz
    simp only [chainTransport]
    rw [ih hlt.le, block_gauge_child_C S F u hjk (parent S (0 + r) (chainSite S 0 x r)) (hCh (0 + r) hlt _ hpar)
      (hChu (0 + r) hlt _ hpar)]
    rw [← chainPoint_site S (hlt.trans_le p.property.1) (chainSite S 0 x r)]
    show _ = u (liftSite[S] (0 + r + 1) (parent S (0 + r) (chainSite S 0 x r))) * _ * _
    group

/-- **`W_{F^u}(y, x) = ū(x)W_F(y, x)u(x)^{−1}`**, complex `u`, given the charts at `F` and `F^u` on the block of `x`. -/
theorem blockChainTransport_gauge_C (S : SeqDom) (F : Cfg[S]) (u : Fine[S] → GLN) (x : Fine[S])
    (hCh : BlockCharts S (determiningBlockOfFine S x) F) (hChu : BlockCharts S (determiningBlockOfFine S x) (F.gauge u)) :
    blockChainTransport S (F.gauge u) x = blockConst S u x * blockChainTransport S F x * (u x)⁻¹ := by
  set p := determiningBlockOfFine S x with hpdef
  have hx : levelPoint S 0 x ∈ S.Δy p.val := mem_determiningBlockOfFine S x
  have h := chainTransport_gauge_block_C S F u p hCh hChu x hx p.val.1 (by rw [Nat.zero_add])
  have htop : liftSite[S] (0 + p.val.1) (chainSite S 0 x p.val.1) = crd S 0 p.val.2 :=
    lift_top S p (0 + p.val.1) (Nat.zero_add _) _ (chainSite_mem_block S p 0 x hx p.val.1 (by rw [Nat.zero_add]))
  rw [htop] at h
  exact h

open Classical in
/-- **`W_{𝐔(q^u)} = ūW_{𝐔(q)}u^{−1}` at two representatives**, complex `u` (see the module documentation). -/
theorem cube_transport_gauge_C (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
    ∀ (u : Site (SequenceAverages.N0 S) → Matˣ) U' A'',
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ (gaugePair S u q) U' A'' → ∀ x,
      blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (pairConfig S (gaugePair S u q)) x =
        blockConst (cubeT S Q n hn k) u x *
          blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (pairConfig S q) x *
          (u x)⁻¹ := by
  obtain ⟨c₃, hc₃, hPC⟩ := cube_pair_charts G hG hGc R₀ P₀ hP₀
  refine ⟨c₃, hc₃, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k α₀ α₁ hα₀ hα₁ hsm q U A' hq u U' A'' hq' x
  have hagr : ∀ μ (z : Site (SequenceAverages.N0 S)), S.ef z ∈ cube0 S n k → S.ef (z + unit _ μ) ∈ cube0 S n k →
      pairConfig S (gaugePair S u q) μ z = (pairConfig S q).gauge u μ z := fun μ z h1 h2 =>
    pairConfig_gaugePair S q u (c := (μ, z)) ⟨h1, h2⟩
  rw [derived_blockChainTransport_local S Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k) _ _ hagr x]
  have e1 := derived_blockChainTransport_eq S Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
    ((pairConfig S q).gauge u) x
  have e2 := derived_blockChainTransport_eq S Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k) (pairConfig S q) x
  let T := cubeT S Q n hn k
  let p : BPt T := determiningBlockOfFine T x
  refine e1.symm.trans ((blockChainTransport_gauge_C T (pairConfig S q) u x (fun j hj z hz => ?_)
    (fun j hj z hz => ?_)).trans (congrArg (fun W => blockConst T u x * W * (u x)⁻¹) e2))
  · rcases Nat.eq_zero_or_pos p.val.1 with h0 | hpos
    · have h0' : (determiningBlockOfFine T x).val.1 = 0 := h0
      exact absurd hj (by omega)
    · exact hPC c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm q U A' hq p hpos j hj z hz
  · rcases Nat.eq_zero_or_pos p.val.1 with h0 | hpos
    · have h0' : (determiningBlockOfFine T x).val.1 = 0 := h0
      exact absurd hj (by omega)
    · have hag : AgreesOnDeterminingBlock T p 0 (pairConfig S (gaugePair S u q)) ((pairConfig S q).gauge u) :=
        fun μ z' hz' hz'' => hagr μ z' (block_subset_cube0 Q hn k p hpos hz') (block_subset_cube0 Q hn k p hpos hz'')
      exact meanChart_block_congr T p hag hj z hz
        (hPC c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm (gaugePair S u q) U' A'' hq' p hpos j hj z hz)

open Classical in
/-- **`lem:covariant-gauge`(ii) for complex `u`**: `Θ(q^u)(x) = u(x_□)Θ(q)(x)u(x)^{−1}` at the sites of `□₀`. -/
theorem cube_theta_cov_C (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ {xb : Site (SequenceAverages.N0 S)} (g : CubeGauge Q n hn k α₀ α₁ xb)
      q U A' (u : Site (SequenceAverages.N0 S) → Matˣ) U' A'', (∀ x, u x ∈ G.complexified) →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ (gaugePair S u q) U' A'' →
      ∀ x ∈ fineSet S (cube0 S n k),
        cubeTheta g (gaugePair S u q) U' A'' x = u xb * cubeTheta g q U A' x * (u x)⁻¹ := by
  obtain ⟨c₁, hc₁, hTG⟩ := cube_transport_gauge_C G hG hGc R₀ P₀ hP₀
  obtain ⟨c₂, hc₂, hBC⟩ := cube_block_clause G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM h10 n hn k α₀ α₁ hα₀ hα₁ hsm xb g q U A' u U' A'' hu hq hq' x hx
  obtain ⟨ub, hfix, hgauge, -, hw, -⟩ := g.cov q U A' u U' A'' hu hq hq'
  obtain ⟨cc⟩ := cube_chart_nonempty hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM n hn k
  have hub : ub x = blockConst (cubeT S Q n hn k) u x :=
    hBC c₁₁ hc₁₁ (hc₁₁₀.trans (min_le_right _ _)) S Q hSL hSame hϱ hM h10 n hn k cc hα₀ hα₁ hsm q U A' u U' A''
      ub hq hq' hfix hgauge (determiningBlockOfFine (cubeT S Q n hn k) x) x
      (mem_determiningBlockOfFine (cubeT S Q n hn k) x)
  have hT := hTG c₁₁ hc₁₁ (hc₁₁₀.trans (min_le_left _ _)) S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm q U A' hq u U' A''
    hq' x
  show g.w (gaugePair S u q) U' A'' x * _ = u xb * (g.w q U A' x * _) * (u x)⁻¹
  rw [hw x hx, hT, ← hub]
  group

end RetainedSmallField
end CoreLean

end
