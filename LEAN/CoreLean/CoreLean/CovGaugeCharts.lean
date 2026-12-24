module

public import CoreLean.P3B26b
public import CoreLean.CubeBlockChar
public import CoreLean.CubeRepCharts
public import CoreLean.WalkAverageCharts
public import CoreLean.CubeDerivedRep
public import CoreLean.LP4r
public import CoreLean.LP4q

@[expose] public section

/-! # `lem:covariant-gauge`, CVG2: the charts of the averages of a representative on the determining blocks

Proof of `lem:covariant-gauge`(iii): the recursion `g(x_l) = g(x_{l+1})M^l(𝐔)_m(x_{l+1}, x_l)` uses the mean transports
of the averages of `𝐔` itself along the chains of a block, so that those averages must lie in the charts of the mean at
the points of the block. These are the hypotheses of `lem:block-average-transports`, under which the cone conditions
`QGood1` hold at every bond with an end in `Ω_j` (`supported_QGood1`), in particular at the bond in the direction `0` at
the top point of a block. The cone conditions at a bond contain those at its base point (`QChart_of_QGood1`), which
contain the conditions at all the points below it, the children `ofs(up y, offP x)` of each point; along the chains of the
block these are all its points (`qChart_block`, by the parent chain, `parentCoordinate_eq_ofs`). At each point the
averages are `GoodAt`, hence in the chart of the mean (`meanChart_of_goodAt`): `blockCharts_of_qGood1`,
`supported_blockCharts`. At a representative of `𝔘^c_{n+1}(□₀; α'₀, α'₁)` these hypotheses hold on `T_□` with the real
part and the form of the representative and the radii `α'₀` and `ρ = 2α'₁ + c₁₁/M` (`cube_move_setup`, from
`cube_layer_bounds` and `cube_smallness` as in `cube_derived_rep`), and the configuration of the representative agrees on the bonds of a block
of the scale `≥ 1`, which lies in `□₀`, with the move on `T_□` (`restrict_pair_eq_move`, `meanChart_block_congr`):
`cube_pair_charts`.
* `qChart_block`, `blockCharts_of_qGood1`, `supported_blockCharts`, `cube_move_setup`, `cube_pair_charts`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge RetainedInteriorParentChain
  RelativeAverage RetainedVariational BlockPaths LatticePaths PairConcrete StepCubes WalkLocal SequenceOperators

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-- **The site cones descend along the chains of a block.** -/
theorem qChart_block (S : SeqDom) (F : Cfg[S]) (p : BPt S)
    (htop : SFCov.QChart (hS S) S.mT S.k F p.val.1 (crd S p.val.1 p.val.2)) :
    ∀ r (m : ℕ) (z : Level[S,m]), levelPoint S m z ∈ S.Δy p.val → m + r = p.val.1 →
      SFCov.QChart (hS S) S.mT S.k F m z := by
  intro r
  induction r with
  | zero =>
    intro m z hz hmr
    have hm : m = p.val.1 := by omega
    subst hm
    rw [at_top_eq_centre S p z hz]
    exact htop
  | succ r ih =>
    intro m z hz hmr
    have hlt : m < p.val.1 := by omega
    have hjk := hlt.trans_le p.property.1
    have hpar := parent_mem_determining_block S p hlt z hz
    have hq : SFCov.QChart (hS S) S.mT S.k F (m + 1) (parent S m z) := ih (m + 1) (parent S m z) hpar (by omega)
    have h2 := hq.2 (parentCoordinate S m z)
    rw [← parentCoordinate_eq_ofs S hjk z] at h2
    exact h2

/-- **The charts of the averages on a block, from the cone conditions at its top point.** -/
theorem blockCharts_of_qGood1 (S : SeqDom) (F : Cfg[S]) (p : BPt S)
    (hsize : ∀ l, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l) (μ : Fin 4)
    (hQ : SFCov.QGood1 (hS S) S.mT S.k F p.val.1 μ (crd S p.val.1 p.val.2)) : BlockCharts S p F := by
  have htop := SFCov.QChart_of_QGood1 _ _ _ hsize F _ _ _ hQ
  intro j hj y hy
  have hq := qChart_block S F p htop (p.val.1 - (j + 1)) (j + 1) y hy (by omega)
  exact CoreLean.SFCov.chart_of_goodAt hq.1

/-- **The charts of the averages of the supported move on every determining block**, under the hypotheses of
`lem:block-average-transports`. -/
theorem supported_blockCharts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : SeqDom), hS T = h → 2 ≤ T.mT → ∀ (W : Set Fine[T]), SupportCollar T W →
      2 * T.L ≤ T.R * T.L ^ T.mM → ∀ (U : SupportedConfig T W N), (∀ b, U b ∈ G.carrier) →
      ∀ (A' : supportBondSet T W → Mat), (∀ b, A' b ∈ G.lieC) →
      ∀ (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 < α₁ → (T.L : ℝ) ^ 2 * α₀ ≤ c → (T.L : ℝ) * α₁ ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i ∩ W) μ ν x →
        hs ((plaq (supportedConfigValue T W U) μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k i) ^ 2) →
      (∀ i (b : supportBondSet T W), b.val ∈ supportBondSet T (T.ef ⁻¹' T.Ω i ∩ W) →
        sp T.L T.k i * ‖A' b‖ ≤ α₁) →
      ∀ p : BPt T, BlockCharts T p (supportedConfigValue T W (supportMove U A')) := by
  obtain ⟨c, hc, hQ⟩ := supported_QGood1 G hG hGc h hh
  refine ⟨c, hc, ?_⟩
  intro T hTh hmT W hW hRM U hUG A' hA'lie α₀ α₁ hα₀ hα₁ hαc hα₁c hPl hA p
  have hsize : ∀ l, 4 * hS T + 2 ≤ nn (hS T) T.mT T.k l := fun l => by
    have := level_size_all T hmT l; omega
  refine blockCharts_of_qGood1 T _ p hsize 0 ?_
  refine hQ T hTh hmT W hW hRM U hUG A' hA'lie α₀ α₁ hα₀ hα₁ hαc hα₁c hPl hA p.val.1 p.property.1 _ 0 (Or.inl ?_)
  rw [levelPoint_crd T p.property.1 p.property.2.1.2]
  exact p.property.2.1.1

/-- **The move on `T_□` at a representative.** For a representative `(𝐔, A')` of `𝔘^c_{n+1}(□₀; α'₀, α'₁)` with
`M(α'₀ + α'₁) ⩽ c₁₁` small, the reblocked sequence `T_□` has the collar and the sizes of the supported lemmata, the real
part `U` restricted to `□₀` is `G`-valued with the plaquette bounds `α'₀` on the layers, and the form `A'` satisfies the
layer bounds with the radius `ρ = 2α'₁ + c₁₁/M` (`cube_layer_bounds`); `L²α'₀`, `Lρ` and `L²ρ` are at most a given
`m > 0` (`cube_smallness` at `m/L`); and the configuration of the representative restricted to `□₀` is the move
`e^{ia₀A'}U` (`restrict_pair_eq_move`). -/
theorem cube_move_setup (G : GaugeGroup N) (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) {m : ℝ} (hm : 0 < m) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      SupportCollar (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) ∧
      2 * (cubeT S Q n hn k).L ≤ (cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM ∧
      hS (cubeT S Q n hn k) = hS R₀ ∧ 2 ≤ (cubeT S Q n hn k).mT ∧
      (∀ b, restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U) b ∈ G.carrier) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ ((cubeT S Q n hn k).L : ℝ) ^ 2 * α₀ ≤ m ∧ ((cubeT S Q n hn k).L : ℝ) * ρ ≤ m ∧
        ((cubeT S Q n hn k).L : ℝ) ^ 2 * ρ ≤ m ∧
        (∀ i μ ν x, μ ≠ ν → PlaqIn ((cubeT S Q n hn k).ef ⁻¹' (cubeT S Q n hn k).Ω i ∩
            (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)) μ ν x →
          hs ((plaq (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
              (supportedConfigValue S (fineSet S (cube0 S n k)) U))) μ ν x : Mat) - 1) ≤
            α₀ * (a0 (cubeT S Q n hn k) / sp (cubeT S Q n hn k).L (cubeT S Q n hn k).k i) ^ 2) ∧
        (∀ i (b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)),
          b.val ∈ supportBondSet (cubeT S Q n hn k) ((cubeT S Q n hn k).ef ⁻¹' (cubeT S Q n hn k).Ω i ∩
            (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)) →
          sp (cubeT S Q n hn k).L (cubeT S Q n hn k).k i * ‖formT S Q n hn k A' b‖ ≤ ρ) ∧
      restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q) =
        supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportedConfigValue S (fineSet S (cube0 S n k)) U)) (formT S Q n hn k A') := by
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  have hL0 : (0 : ℝ) < R₀.L := lt_of_lt_of_le one_pos hL1
  obtain ⟨c₀, hc₀, hSm⟩ := cube_smallness N hL1 (div_pos hm hL0) one_pos one_pos (le_refl (0 : ℝ))
  refine ⟨c₀, hc₀, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k α₀ α₁ hα₀ hα₁ hsm q U A' hq
  have hLL : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have ha := a0_pos S
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hr0 : 0 < a0 S / sp S.L S.k (n + 1) := div_pos ha hsp
  have hr1 : a0 S / sp S.L S.k (n + 1) ≤ 1 := by
    rw [div_le_one hsp]
    unfold sp a0
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have h2 := eta_pos (k := S.k) S.Lpos
    nlinarith only [h1, h2]
  have hℓr := (side_ratio S n).trans (congrArg (fun t : ℝ => 12 * (S.L : ℝ) ^ S.mM / t) hLL)
  obtain ⟨hρα, hρ0, -, -, h1, h2, -⟩ :=
    hSm c₁₁ hc₁₁ hc₁₁₀ (ℓ := 2 * (6 * S.L ^ (S.mM + n))) hM1 hr0 hr1 hℓr hα₀ hα₁ hsm
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = 2 * α₁ + c₁₁ / (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  rw [← hρd] at hρα hρ0 h2
  -- `L²α'₀ ⩽ m/L ⩽ m`, `Lρ ⩽ m/L ⩽ m`, `L²ρ = L·Lρ ⩽ m`
  have hmL : m / R₀.L ≤ m := div_le_self hm.le hL1
  have h2' : (R₀.L : ℝ) ^ 2 * ρ ≤ m := by
    have e : (R₀.L : ℝ) ^ 2 * ρ = R₀.L * (R₀.L * ρ) := by ring
    rw [e]
    calc (R₀.L : ℝ) * (R₀.L * ρ) ≤ R₀.L * (m / R₀.L) := mul_le_mul_of_nonneg_left h2 hL0.le
      _ = m := by field_simp
  have h1' := h1.trans hmL
  have h2'' := h2.trans hmL
  rw [← hLL] at h1' h2' h2''
  have hqe : q = cubeMkPair n k A' U q.2 := Prod.ext (funext hq.rep) rfl
  have bondA : ∀ b : XBonds S (cube0 S n k), sp S.L S.k (n + 1) * ‖A' b‖ ≤ ρ := fun b => by
    have h1 : ‖formValue S (cube0 S n k) A' b.val.1 b.val.2‖ ≤
        sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
        q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1)
        (f := fun q => ‖formValue S (cube0 S n k) A' q.1 q.2‖) (a := b.val) b.2
    rw [formValue_on S A' b.2] at h1
    exact ((mul_le_mul_of_nonneg_left h1 hsp.le).trans hq.form_sup).trans hρα.le
  have hUG : LatticeKappa.IsGField G (supportedConfigValue S (fineSet S (cube0 S n k)) U) := fun μ y => by
    unfold supportedConfigValue
    split_ifs
    · exact hq.real_mem _
    · exact G.carrier.one_mem
  obtain ⟨hcol, hRM, hTh, -, -, hmT, -, -, -, -, -, hempty, -⟩ :=
    cube_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM (l := n + 1) (by omega) hn (isScaleCube_stepCube S n k)
  obtain ⟨hPl, hAl⟩ := cube_layer_bounds S Q hn (cube0 S n k) hempty
    (supportedConfigValue S (fineSet S (cube0 S n k)) U) (c₁ := ρ) hα₀ hq.real_plaq
  refine ⟨hcol, hRM, hTh, hmT, fun b => hUG _ _, ρ, hρ0, h1', h2'', h2', hPl,
    hAl (formT S Q n hn k A') (fun b => bondA ⟨b.val, b.2⟩), ?_⟩
  rw [hqe]
  exact restrict_pair_eq_move Q n hn k U q.2 A'

/-- **The transport `T_𝐔` reads the configuration on the bonds of `□₀` only**, and it is that of the reblocked sequence
`T_□` (`derived_blockChainTransport_eq`, `derived_blockChainTransport_local`). -/
theorem cube_transport_restrict {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ)
    (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (F : Cfg[S]) (x : Fine[S]) :
    blockChainTransport (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
      (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) F)) x =
      blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) F x :=
  (derived_blockChainTransport_eq S Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k) _ x).trans
    (derived_blockChainTransport_local S Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k) _ _
      (fun ν z h1 h2 => support_config_value_on (cubeT S Q n hn k) _ F ν z ⟨h1, h2⟩) x)

/-- **The charts of the averages of a representative on the determining blocks of `T_□`** of the scale `≥ 1`. -/
theorem cube_pair_charts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
    ∀ p : BPt (cubeT S Q n hn k), 1 ≤ p.val.1 → BlockCharts (cubeT S Q n hn k) p (pairConfig S q) := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cB, hcB, hB⟩ := supported_blockCharts G hG hGc (hS R₀) hh
  obtain ⟨c₀, hc₀, hSet⟩ := cube_move_setup G hG R₀ P₀ hP₀ hcB
  refine ⟨c₀, hc₀, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k α₀ α₁ hα₀ hα₁ hsm q U A' hq p hp
  obtain ⟨hcol, hRM, hTh, hmT, hUG, ρ, hρ0, h1, h2, -, hPl, hAT, hpair⟩ :=
    hSet c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm q U A' hq
  have hBC := hB (cubeT S Q n hn k) hTh hmT _ hcol hRM _ hUG (formT S Q n hn k A')
    (formT_mem Q n hn k hq.form_mem) α₀ ρ hα₀ hρ0 h1 h2 hPl hAT p
  rw [← hpair] at hBC
  have hag : AgreesOnDeterminingBlock (cubeT S Q n hn k) p 0
      (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (pairConfig S q))) (pairConfig S q) := fun μ z hz hz' =>
    support_config_value_on (cubeT S Q n hn k) _ (pairConfig S q) μ z
      ⟨block_subset_cube0 Q hn k p hp hz, block_subset_cube0 Q hn k p hp hz'⟩
  intro j hj y hy
  exact meanChart_block_congr (cubeT S Q n hn k) p hag hj y hy (hBC j hj y hy)

end RetainedSmallField
end CoreLean

end
