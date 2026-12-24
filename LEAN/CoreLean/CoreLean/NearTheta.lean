module

public import CoreLean.NearIdentity
public import CoreLean.RetainedAdmissiblePairComplete
public import CoreLean.NearConj
public import CoreLean.CubePointHelpers
public import CoreLean.CubeContourHolo
public import CoreLean.SupportContinuation
public import CoreLean.CubeZGood
public import CoreLean.P3B20

@[expose] public section

/-! # `prop:near-pairs`, NP21: the transformation `θ` of step 6 and its size

Proof of `prop:near-pairs`, "The plaquettes and the current at `τ = 1`": "Telescoping `g_j` along the chains of `𝖲_j`
… `θ(x₀) = w_{B(0)}(x₀)^{−1}w_cg(y)T^{(j)}(x₀)` … within `Cα'₁` of `id`".

*The chain transport at the base `id`.* At the base `id` the admissible transformation `u` of a configuration `F` and the
chain transport `W(y, x)` of `F` obey the same recursion along the chain of a determining block, `u(x_l) =
u(x_{l+1})M^l(F)_m(x_{l+1}, x_l)` (`admissibleTransformation_chainRecursion`, the transports of the averages of `id`
being `id`: `averaged_oneC`, `trans_oneC`), and `W(y, y) = id`; so `u(x) = u(y)W(y, x)` (`admissible_chain_oneC`,
by induction as `axialRep_chain`), that is `W(y, x) = u(y)^{−1}u(x)` (`blockChainTransport_eq_admissible`).
* `admissible_chain_oneC`, `blockChainTransport_eq_admissible`. -/

open Set
open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedInteriorParentChain RetainedChainTransport RetainedAxialRepresentative RetainedAdmissiblePair StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- **`u(x) = u(y)W(y, x)` at the base `id`** along the chain of a determining block. -/
theorem admissible_chain_oneC (S : SeqDom) (F : Cfg[S]) (p : BPt S) :
    ∀ r (m : ℕ) (z : Level[S,m]) (hz : levelPoint S m z ∈ S.Δy p.val) (hmr : m + r = p.val.1),
      admissibleTransformation S .mean (RelativeAverage.oneC : Cfg[S]) F (liftSite[S] m z) =
        admissibleTransformation S .mean (RelativeAverage.oneC : Cfg[S]) F
          (liftSite[S] p.val.1 (crd S p.val.1 p.val.2)) *
        chainTransport S .mean F m z r (hmr ▸ p.property.1) := by
  intro r
  induction r with
  | zero =>
    intro m z hz hmr
    have hm : m = p.val.1 := by omega
    subst hm
    rw [at_top_eq_centre S p z hz]
    exact (mul_one _).symm
  | succ r ih =>
    intro m z hz hmr
    have hlt : m < p.val.1 := by omega
    have hjk := hlt.trans_le p.property.1
    have hpar := parent_mem_determining_block S p hlt z hz
    have hz' := parentCoordinate_eq_ofs S hjk z
    have H := admissibleTransformation_chainRecursion S .mean (RelativeAverage.oneC : Cfg[S]) F p hlt
      (parent S m z) hpar (parentCoordinate S m z)
    simp only at H
    have hb1 : blockTransport .mean (RelativeAverage.oneC : Config N (nn (hS S) S.mT S.k m))
        (embedSite[S] m (parent S m z)) (hS S) (parentCoordinate S m z) = 1 :=
      RelativeAverage.trans_oneC _ _ _
    rw [RetainedGauge.averaged_oneC, hb1, _root_.inv_one, one_mul, ← hz'] at H
    rw [H, ih (m + 1) (parent S m z) hpar (by omega), chainTransport_peel S .mean F m z r, mul_assoc]
    unfold parentCoordinate
    rw [dif_pos hjk]
    rfl

/-- **`W(y, x) = u(y)^{−1}u(x)`** at the base `id`, `y` the centre of the determining block of `x`. -/
theorem blockChainTransport_eq_admissible (S : SeqDom) (F : Cfg[S]) (x : Fine[S]) :
    blockChainTransport S F x =
      (admissibleTransformation S .mean (RelativeAverage.oneC : Cfg[S]) F
        (liftSite[S] (determiningBlockOfFine S x).val.1
          (crd S (determiningBlockOfFine S x).val.1 (determiningBlockOfFine S x).val.2)))⁻¹ *
      admissibleTransformation S .mean (RelativeAverage.oneC : Cfg[S]) F x := by
  have h := admissible_chain_oneC S F (determiningBlockOfFine S x) _ 0 x (mem_determiningBlockOfFine S x)
    (Nat.zero_add _)
  have e : liftSite[S] 0 x = x := rfl
  rw [e] at h
  rw [h, ← mul_assoc, inv_mul_cancel, one_mul]
  rfl

/-- `e^{ia₀·0}id = id`. -/
theorem moveC_oneC_zero (T : SeqDom) :
    AverageHolo.moveC (RelativeAverage.oneC : Cfg[T]) (aC T • (0 : Form1 N (SequenceAverages.N0 T))) =
      RelativeAverage.oneC := by
  funext μ x
  apply Units.ext
  simp only [AverageHolo.moveC, smul_zero, Pi.zero_apply, Units.val_mul, expU_val, NormedSpace.exp_zero,
    one_mul]

/-- **The admissible transformation at the base `id` is close to `id`** (`lem:gauged-bound` in the form of
`retained_admissible_pair_small_fields_all_scales`, with the form `0` and the field `H`): if `a‖H‖ ⩽ ρ` at every bond,
with the spacing of the point, and `ρ` is small, then `u = u(id, e^{ia₀H})` satisfies `‖u − id‖, ‖u⁻¹ − id‖ ⩽ Cρ`, and
`u` is the transformation with the principal logarithm. -/
theorem admissible_oneC_size (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cs C : ℝ, 0 < cs ∧ 0 ≤ C ∧ ∀ (T : SeqDom), hS T = h → 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
      ∀ (H : Form1 N (SequenceAverages.N0 T)) (ρ : ℝ), 0 ≤ ρ → ρ ≤ cs →
      (∀ μ x, vectorBlockSpacing T x * ‖H μ x‖ ≤ ρ) → ∀ x : Fine[T],
        ‖((admissibleTransformation T .mean RelativeAverage.oneC
          (AverageHolo.moveC RelativeAverage.oneC (aC T • H)) x : GLN) : Mat) - 1‖ ≤ C * ρ ∧
        ‖(((admissibleTransformation T .mean RelativeAverage.oneC
          (AverageHolo.moveC RelativeAverage.oneC (aC T • H)) x)⁻¹ : GLN) : Mat) - 1‖ ≤ C * ρ ∧
        principalAdmissibleTransformation T .mean RelativeAverage.oneC
            (AverageHolo.moveC RelativeAverage.oneC (aC T • H)) x =
          admissibleTransformation T .mean RelativeAverage.oneC
            (AverageHolo.moveC RelativeAverage.oneC (aC T • H)) x := by
  obtain ⟨c₄, -, cSmall, C₁, C₂, hc₄, -, hcS, hC₁, hC₂, -, -, -, hP⟩ :=
    retained_admissible_pair_small_fields_all_scales (N := N) G hGc h hh (r₀ := 1) one_pos
  have hPS : 0 < pairSizeConstant c₄ C₁ C₂ :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 32 * C₁ + 4 * C₂) (le_max_left _ _)
  refine ⟨min (cSmall / 2) (1 / pairSizeConstant c₄ C₁ C₂), 12 * C₁,
    lt_min (by positivity) (by positivity), by positivity, ?_⟩
  intro T hTh hRM H ρ hρ hρc hH x
  have hρS : ρ ≤ cSmall / 2 := hρc.trans (min_le_left _ _)
  have hρP : pairSizeConstant c₄ C₁ C₂ * ρ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (hρc.trans (min_le_right _ _)) hPS.le
    rwa [mul_one_div_cancel hPS.ne'] at this
  have hOneG : LatticeKappa.IsGField G (RelativeAverage.oneC : Cfg[T]) := fun _ _ => G.carrier.one_mem
  have hPl : ∀ j ≤ T.k, ∀ μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω j) μ ν x →
      hs ((plaq (RelativeAverage.oneC : Cfg[T]) μ ν x : Mat) - 1) ≤ 0 * (a0 T / sp T.L T.k j) ^ 2 :=
    fun _ _ _ _ _ _ _ => by
      rw [LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero, zero_mul]
  obtain ⟨hAP, -⟩ := hP T hTh hRM RelativeAverage.oneC 0 H 0 le_rfl (by rw [mul_zero]; exact hcS.le) hOneG hPl
    (fun μ y => ⟨by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; positivity,
      (hH μ y).trans hρS⟩)
  have hpt : pairTransformation T RelativeAverage.oneC 0 H x =
      admissibleTransformation T .mean RelativeAverage.oneC
        (AverageHolo.moveC RelativeAverage.oneC (aC T • H)) x := by
    unfold pairTransformation
    rw [moveC_oneC_zero]
  have hprin := hAP.principal x
  rw [moveC_oneC_zero, hpt] at hprin
  have hbd : ‖((pairTransformation T RelativeAverage.oneC 0 H x : GLN) : Mat) - 1‖ ≤ 12 * C₁ * ρ ∧
      ‖(((pairTransformation T RelativeAverage.oneC 0 H x)⁻¹ : GLN) : Mat) - 1‖ ≤ 12 * C₁ * ρ := by
    set p := determiningBlockOfFine T x with hpdef
    have hx : T.ef x ∈ T.Δy p.val := mem_determiningBlockOfFine T x
    rcases Nat.eq_zero_or_pos p.val.1 with h0 | hpos
    · rw [hAP.scale_zero p h0 x hx]
      simp only [Units.val_one, _root_.inv_one, sub_self, norm_zero]
      exact ⟨by positivity, by positivity⟩
    · obtain ⟨ht0, htρ, -⟩ := admissibleBlockFieldSize_bounds T p H hρ hH
      obtain ⟨-, ht'0, -⟩ := admissibleBlockFieldSize_bounds T p (0 : Form1 N (SequenceAverages.N0 T)) le_rfl
        (fun μ y => by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero])
      have h1 : pairSizeConstant c₄ C₁ C₂ * admissibleBlockFieldSize T p H ≤ 1 :=
        (mul_le_mul_of_nonneg_left htρ hPS.le).trans hρP
      have h2 : pairSizeConstant c₄ C₁ C₂ * admissibleBlockFieldSize T p (0 : Form1 N (SequenceAverages.N0 T)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left ht'0 hPS.le
        rw [mul_zero] at this
        linarith
      obtain ⟨hu, hu', -⟩ := hAP.size p hpos h1 h2 x hx
      have h3 : 12 * C₁ * admissibleBlockFieldSize T p H ≤ 12 * C₁ * ρ :=
        mul_le_mul_of_nonneg_left htρ (by positivity)
      exact ⟨hu.trans h3, hu'.trans h3⟩
  rw [hpt] at hbd
  exact ⟨hbd.1, hbd.2, hprin⟩

/-- `‖g‖ ⩽ 1 + ε` for `‖g − id‖ ⩽ ε`. -/
theorem norm_le_one_add_of_sub {g : Mat} {ε : ℝ} (h : ‖g - 1‖ ≤ ε) : ‖g‖ ≤ 1 + ε := by
  calc ‖g‖ = ‖1 + (g - 1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖(1 : Mat)‖ + ‖g - 1‖ := norm_add_le _ _
    _ ≤ 1 + ε := by rw [norm_one]; linarith

/-- **The conjugation by `θ = m·w_r·w_c`**, `w_r ∈ G`: `|θYθ^{−1}| ⩽ ‖m‖‖m^{−1}‖‖w_c‖‖w_c^{−1}‖|Y|` for the
Hilbert–Schmidt norm, and the same for the operator norm (`Ad_{w_r}` preserves both, `lem:norms`(iii)). -/
theorem conj_theta_le (G : GaugeGroup N) {m wr wc : GLN} (hwr : wr ∈ G.carrier) (Y : Mat) :
    hs (Ad (m * wr * wc) Y) ≤
        (‖(m : Mat)‖ * ‖((m⁻¹ : GLN) : Mat)‖) * (‖(wc : Mat)‖ * ‖((wc⁻¹ : GLN) : Mat)‖) * hs Y ∧
      ‖Ad (m * wr * wc) Y‖ ≤
        (‖(m : Mat)‖ * ‖((m⁻¹ : GLN) : Mat)‖) * (‖(wc : Mat)‖ * ‖((wc⁻¹ : GLN) : Mat)‖) * ‖Y‖ := by
  rw [Ad_mul, Ad_mul]
  have hs1 : ∀ (g : GLN) (X : Mat), hs (Ad g X) ≤ ‖(g : Mat)‖ * ‖((g⁻¹ : GLN) : Mat)‖ * hs X := fun g X => by
    unfold Ad
    calc hs ((g : Mat) * X * ((g⁻¹ : GLN) : Mat)) ≤ ‖(g : Mat)‖ * hs X * ‖((g⁻¹ : GLN) : Mat)‖ :=
        hs_mul_mul_le _ _ _
      _ = _ := by ring
  have hn1 : ∀ (g : GLN) (X : Mat), ‖Ad g X‖ ≤ ‖(g : Mat)‖ * ‖((g⁻¹ : GLN) : Mat)‖ * ‖X‖ := fun g X => by
    unfold Ad
    calc ‖(g : Mat) * X * ((g⁻¹ : GLN) : Mat)‖ ≤ ‖(g : Mat)‖ * ‖X‖ * ‖((g⁻¹ : GLN) : Mat)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = _ := by ring
  have hm0 : 0 ≤ ‖(m : Mat)‖ * ‖((m⁻¹ : GLN) : Mat)‖ := by positivity
  constructor
  · calc hs (Ad m (Ad wr (Ad wc Y))) ≤ ‖(m : Mat)‖ * ‖((m⁻¹ : GLN) : Mat)‖ * hs (Ad wr (Ad wc Y)) := hs1 _ _
      _ = ‖(m : Mat)‖ * ‖((m⁻¹ : GLN) : Mat)‖ * hs (Ad wc Y) :=
          congrArg (‖(m : Mat)‖ * ‖((m⁻¹ : GLN) : Mat)‖ * ·) (GaugeGroup.hs_Ad hwr _)
      _ ≤ ‖(m : Mat)‖ * ‖((m⁻¹ : GLN) : Mat)‖ * (‖(wc : Mat)‖ * ‖((wc⁻¹ : GLN) : Mat)‖ * hs Y) :=
          mul_le_mul_of_nonneg_left (hs1 _ _) hm0
      _ = _ := by ring
  · calc ‖Ad m (Ad wr (Ad wc Y))‖ ≤ ‖(m : Mat)‖ * ‖((m⁻¹ : GLN) : Mat)‖ * ‖Ad wr (Ad wc Y)‖ := hn1 _ _
      _ = ‖(m : Mat)‖ * ‖((m⁻¹ : GLN) : Mat)‖ * ‖Ad wc Y‖ :=
          congrArg (‖(m : Mat)‖ * ‖((m⁻¹ : GLN) : Mat)‖ * ·) (GaugeGroup.opNorm_Ad hwr _)
      _ ≤ ‖(m : Mat)‖ * ‖((m⁻¹ : GLN) : Mat)‖ * (‖(wc : Mat)‖ * ‖((wc⁻¹ : GLN) : Mat)‖ * ‖Y‖) :=
          mul_le_mul_of_nonneg_left (hn1 _ _) hm0
      _ = _ := by ring

/-- `e^{ia₀A} ∈ G^c` for `A ∈ 𝔤^c`. -/
theorem expU_aC_mem_complexified (hG : G.LieInput) (S : SeqDom) {A : Mat} (hA : A ∈ G.lieC) :
    expU ((Complex.I * aC S) • A) ∈ G.complexified := by
  rw [mul_smul]
  exact Subgroup.subset_closure ⟨aC S • A, (G.lieCSubmodule hG).smul_mem _ hA, rfl⟩

/-- **The gauge of contours has its values in `G^c`** (the complex form of `cubeU_mem`). -/
theorem cubeU_mem_complexified (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) {S : SeqDom} (n : ℕ)
    (k : Fin 4 → Fin (stepQ S n)) {U : SupportedConfig S (fineSet S (cube0 S n k)) N}
    (hU : ∀ b, U b ∈ G.carrier) (J : XBonds S (cube0 S n k) → Mat) {A' : XBonds S (cube0 S n k) → Mat}
    (hA : ∀ b, A' b ∈ G.lieC) (x : Site (SequenceAverages.N0 S)) :
    cubeU S n k (cubeMkPair n k A' U J) x ∈ G.complexified := by
  have hV : ∀ κ y, pairConfig S (cubeMkPair n k A' U J) κ y ∈ G.complexified := fun κ y => by
    simp only [pairConfig, supportedConfigValue, cubeMkPair]
    split_ifs
    · exact G.complexified.mul_mem (expU_aC_mem_complexified hG S (hA _)) (hComplex (hU _))
    · exact G.complexified.one_mem
  exact G.complexified.mul_mem (G.complexified.inv_mem (treeGauge_mem_sub _ hV _ _)) (treeGauge_mem_sub _ hV _ _)

/-- **The transformation of the cube's gauge has its values in `G^c`** at a representative whose data `B''(q)` lie in
the polydisc of the cube chart. -/
theorem cube_w_mem_complexified (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) {S : SeqDom}
    {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)} (c₀ : CubeChart Q n hn k)
    {U : SupportedConfig S (fineSet S (cube0 S n k)) N} (hU : ∀ b, U b ∈ G.carrier)
    (J : XBonds S (cube0 S n k) → Mat) {A' : XBonds S (cube0 S n k) → Mat} (hA : ∀ b, A' b ∈ G.lieC)
    (hB : ‖CubeChart.B Q n hn k (cubeMkPair n k A' U J)‖ < Q.P.C_d * cubeEps S Q)
    (hBl : ∀ cb, CubeChart.B Q n hn k (cubeMkPair n k A' U J) cb ∈ G.lieC) (x : Site (SequenceAverages.N0 S)) :
    c₀.w (cubeMkPair n k A' U J) U x ∈ G.complexified := by
  obtain ⟨-, -, hAll⟩ := c₀.move
  obtain ⟨-, -, hu, -⟩ := hAll _ hB hBl
  have hw'' : c₀.w'' (cubeMkPair n k A' U J) x ∈ G.complexified := by
    have hone : supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (cubeOne S Q n hn k) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
    have e : c₀.w'' (cubeMkPair n k A' U J) x = principalAdmissibleTransformation (cubeT S Q n hn k) .mean
        (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
        (AverageHolo.moveC (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (cubeOne S Q n hn k)) (aC (cubeT S Q n hn k) • c₀.h (cubeMkPair n k A' U J))) x := by
      rw [hone]; rfl
    rw [e]
    exact (hu x).2
  have hc := cubeU_mem_complexified hG hComplex n k hU J hA
  unfold CubeChart.w CubeChart.ghat
  exact G.complexified.mul_mem (G.complexified.mul_mem (G.complexified.inv_mem hw'')
    (G.complexified.mul_mem (hc _) (G.complexified.inv_mem (hc x)))) (hc x)

/-- **The plaquettes and the current of a configuration which is a transform on the bonds of `R`**: if `E = V^θ` on
the bonds with both ends in `R`, `θ` with values in `G^c`, then `E(∂p) = θ(x)V(∂p)θ(x)^{−1}` at the plaquettes with
corners in `R`, and `J(E)(b) = Ad_{θ(x)}J(V)(b)` at the bonds whose six plaquettes have their corners in `R`
(`plaq_gauge`, `current_gauge`, `current_local`). -/
theorem plaq_current_transfer {n : ℕ} [NeZero n] (a : ℂ) (hG : G.LieInput) (E V : Config N n)
    (θ : Site n → GLN) (R : Set (Site n)) (hθ : ∀ x, θ x ∈ G.complexified)
    (hag : ∀ μ y, y ∈ R → y + unit n μ ∈ R → E μ y = (V.gauge θ) μ y) :
    (∀ μ ν x, PlaqIn R μ ν x → plaq E μ ν x = θ x * plaq V μ ν x * (θ x)⁻¹) ∧
    (∀ μ x, SupportCont.Six (PlaqIn R) μ x → current a hG E μ x = Ad (θ x) (current a hG V μ x)) := by
  have hplaq : ∀ μ ν x, PlaqIn R μ ν x → plaq E μ ν x = plaq (V.gauge θ) μ ν x := by
    intro μ ν x ⟨h0, h1, h2, h3⟩
    have h3' : x + unit n ν + unit n μ ∈ R := by rwa [add_right_comm]
    rw [plaq_eq, plaq_eq, hag μ x h0 h1, hag ν (x + unit n μ) h1 h3, hag μ (x + unit n ν) h2 h3',
      hag ν x h0 h2]
  refine ⟨fun μ ν x hp => by rw [hplaq μ ν x hp, plaq_gauge], fun μ x h6 => ?_⟩
  have hagree : SupportCont.Six (SupportCont.BondsAgree E (V.gauge θ)) μ x := by
    intro ν hν
    obtain ⟨hA, hB⟩ := h6 ν hν
    have hBA : ∀ y, PlaqIn R ν μ y → SupportCont.BondsAgree E (V.gauge θ) ν μ y := fun y ⟨h0, h1, h2, h3⟩ => by
      have h3' : y + unit n μ + unit n ν ∈ R := by rwa [add_right_comm]
      exact ⟨hag ν y h0 h1, hag μ (y + unit n ν) h1 h3, hag ν (y + unit n μ) h2 h3', hag μ y h0 h2⟩
    exact ⟨hBA x hA, hBA _ hB⟩
  rw [SupportCont.current_local a hG E (V.gauge θ) μ x hagree, current_gauge a hG V hθ]
  rfl

/-- `a(x)‖A(x)‖ ⩽ ‖A‖_{∞,*}` at every bond, `a(x)` the spacing of the point. -/
theorem vbs_le_landau (T : SeqDom) (V : Cfg[T]) (A : Form1 N (SequenceAverages.N0 T)) (μ : Fin 4) (x : Fine[T]) :
    vectorBlockSpacing T x * ‖A μ x‖ ≤ landauFieldNorm (S := T) V (fun _ => 1) A := by
  have hle := le_landauValueNorm (S := T) (fun _ => 1) (-1) A μ x
  rw [neg_neg, Real.rpow_one] at hle
  simp only [landauSiteWeight, one_mul] at hle
  exact hle.trans (le_max_left _ _)

/-- **The spacing of a point in `𝖲_j` is at most its spacing in `𝖲_{n+1}`**: the domains of `𝖲_j` lie in those of
`𝖲_{n+1}` (`near_Ω_sub`). -/
theorem vbs_near_le {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k) (hjn : j ≤ n + 1) (x : Site (SequenceAverages.N0 S)) :
    vectorBlockSpacing (nearT S Q n k j hj) x ≤
      vectorBlockSpacing (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) x := by
  let Dj := derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)
  let D := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)
  have hxj : Dj.ef x ∈ Dj.Ω (Dj.toDomSeq.sc x) :=
    (mem_toDomSeq_Ω Dj).1 ((Dj.toDomSeq.mem_iff x _).2 le_rfl)
  have hx : D.ef x ∈ D.Ω (Dj.toDomSeq.sc x) := near_Ω_sub S Q hn k hj hjn _ hxj
  have hsc : Dj.toDomSeq.sc x ≤ D.toDomSeq.sc x := (D.toDomSeq.mem_iff x _).1 ((mem_toDomSeq_Ω D).2 hx)
  exact spacing_le_of_sc D hsc

open Classical in
/-- A form on the bonds of a support, continued by `0`. -/
def formOf (T : SeqDom) (W : Set Fine[T]) (A' : supportBondSet T W → Mat) : Form1 N (SequenceAverages.N0 T) :=
  fun ρ x => if hb : (ρ, x) ∈ supportBondSet T W then A' ⟨(ρ, x), hb⟩ else 0

open Classical in
/-- `e^{ia₀A'}U`, continued by `id`, is `e^{ia₀A}` of the continued base, `A` the form continued by `0`. -/
theorem supportMove_value_formOf (T : SeqDom) (W : Set Fine[T]) (U : SupportedConfig T W N)
    (A' : supportBondSet T W → Mat) :
    supportedConfigValue T W (supportMove U A') =
      AverageHolo.moveC (supportedConfigValue T W U) (aC T • formOf T W A') := by
  rw [supportMove_value]
  congr 1
  funext ρ x
  simp only [supportMoveForm, formOf, Pi.smul_apply]
  split_ifs
  · rfl
  · rw [smul_zero]

/-- `‖g^{−1}‖ ⩽ (1 − ε)^{−1}` for `‖g − id‖ ⩽ ε < 1`. -/
theorem norm_inv_le_of_sub {g : GLN} {ε : ℝ} (h1 : ε < 1) (hg : ‖(g : Mat) - 1‖ ≤ ε) :
    ‖((g⁻¹ : GLN) : Mat)‖ ≤ (1 - ε)⁻¹ := by
  have hp : 0 < 1 - ε := by linarith
  have e : ((g⁻¹ : GLN) : Mat) = 1 + ((g⁻¹ : GLN) : Mat) * (1 - (g : Mat)) := by
    rw [mul_sub, mul_one, Units.inv_mul, add_sub_cancel]
  have h : ‖((g⁻¹ : GLN) : Mat)‖ ≤ 1 + ‖((g⁻¹ : GLN) : Mat)‖ * ε := by
    calc ‖((g⁻¹ : GLN) : Mat)‖ = ‖1 + ((g⁻¹ : GLN) : Mat) * (1 - (g : Mat))‖ := by rw [← e]
      _ ≤ ‖(1 : Mat)‖ + ‖((g⁻¹ : GLN) : Mat) * (1 - (g : Mat))‖ := norm_add_le _ _
      _ ≤ 1 + ‖((g⁻¹ : GLN) : Mat)‖ * ε := by
        rw [norm_one]
        gcongr
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
        rw [norm_sub_rev]; exact hg
  rw [inv_eq_one_div (1 - ε), le_div_iff₀ hp]
  nlinarith only [h]

/-- **`‖m‖, ‖m^{−1}‖ ⩽ (1 + ε)³` for `m = u^{−1}v(y)^{−1}v(x)`** with `u`, `v(y)`, `v(x)` and their inverses within `ε`
of `id`. -/
theorem norm_theta_factor_le {u vy vx : GLN} {ε : ℝ}
    (hu : ‖(u : Mat) - 1‖ ≤ ε) (hu' : ‖((u⁻¹ : GLN) : Mat) - 1‖ ≤ ε)
    (hy : ‖(vy : Mat) - 1‖ ≤ ε) (hy' : ‖((vy⁻¹ : GLN) : Mat) - 1‖ ≤ ε)
    (hx : ‖(vx : Mat) - 1‖ ≤ ε) (hx' : ‖((vx⁻¹ : GLN) : Mat) - 1‖ ≤ ε) :
    ‖((u⁻¹ * (vy⁻¹ * vx) : GLN) : Mat)‖ ≤ (1 + ε) ^ 3 ∧
      ‖(((u⁻¹ * (vy⁻¹ * vx))⁻¹ : GLN) : Mat)‖ ≤ (1 + ε) ^ 3 := by
  have h0 : 0 ≤ ε := (norm_nonneg _).trans hu
  have n1 := norm_le_one_add_of_sub hu'
  have n2 := norm_le_one_add_of_sub hy'
  have n3 := norm_le_one_add_of_sub hx
  have n4 := norm_le_one_add_of_sub hx'
  have n5 := norm_le_one_add_of_sub hy
  have n6 := norm_le_one_add_of_sub hu
  constructor
  · rw [Units.val_mul, Units.val_mul]
    calc ‖((u⁻¹ : GLN) : Mat) * (((vy⁻¹ : GLN) : Mat) * (vx : Mat))‖
        ≤ ‖((u⁻¹ : GLN) : Mat)‖ * (‖((vy⁻¹ : GLN) : Mat)‖ * ‖(vx : Mat)‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1 + ε) * ((1 + ε) * (1 + ε)) := by gcongr
      _ = (1 + ε) ^ 3 := by ring
  · rw [mul_inv_rev, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
    calc ‖((vx⁻¹ : GLN) : Mat) * (vy : Mat) * (u : Mat)‖
        ≤ ‖((vx⁻¹ : GLN) : Mat)‖ * ‖(vy : Mat)‖ * ‖(u : Mat)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (1 + ε) * (1 + ε) * (1 + ε) := by gcongr
      _ = (1 + ε) ^ 3 := by ring

/-- **The plaquettes and the current of a transform by `θ = m·w_r·w_c`**: if `E = V^θ` on the bonds of `R`, `θ ∈ G^c`,
`θ = m·w` with `‖m‖, ‖m^{−1}‖ ⩽ K` and `w = w_rw_c` on `R` with `w_r ∈ G`, `‖w_c − id‖ ⩽ ε' < 1`, then
`|E(∂p) − id| ⩽ K²(1 + ε')(1 − ε')^{−1}|V(∂p) − id|` at the plaquettes of `R` and the same for the currents at the
bonds whose six plaquettes lie in `R` (`plaq_current_transfer`, `conj_theta_le`). -/
theorem theta_transfer_bound {n : ℕ} [NeZero n] (a : ℂ) (hG : G.LieInput) (E V : Config N n)
    (θ m w wr wc : Site n → GLN) (R : Set (Site n)) (hθ : ∀ x, θ x ∈ G.complexified)
    (hag : ∀ μ y, y ∈ R → y + unit n μ ∈ R → E μ y = (V.gauge θ) μ y) (hθm : ∀ x, θ x = m x * w x)
    (hw : ∀ x ∈ R, w x = wr x * wc x) (hwr : ∀ x, wr x ∈ G.carrier) {K ε' : ℝ}
    (hm : ∀ x, ‖(m x : Mat)‖ ≤ K ∧ ‖(((m x)⁻¹ : GLN) : Mat)‖ ≤ K) (h1 : ε' < 1)
    (hwc : ∀ x ∈ R, ‖((wc x : GLN) : Mat) - 1‖ ≤ ε') :
    (∀ μ ν x, PlaqIn R μ ν x →
      hs ((plaq E μ ν x : Mat) - 1) ≤ K * K * ((1 + ε') * (1 - ε')⁻¹) * hs ((plaq V μ ν x : Mat) - 1)) ∧
    (∀ μ x, SupportCont.Six (PlaqIn R) μ x →
      ‖current a hG E μ x‖ ≤ K * K * ((1 + ε') * (1 - ε')⁻¹) * ‖current a hG V μ x‖) := by
  obtain ⟨hP, hJ⟩ := plaq_current_transfer a hG E V θ R hθ hag
  -- the factor at a point of `R`
  have hfac : ∀ x ∈ R, ∀ Y : Mat, hs (Ad (θ x) Y) ≤ K * K * ((1 + ε') * (1 - ε')⁻¹) * hs Y ∧
      ‖Ad (θ x) Y‖ ≤ K * K * ((1 + ε') * (1 - ε')⁻¹) * ‖Y‖ := by
    intro x hx Y
    have e : θ x = m x * wr x * wc x := by rw [hθm x, hw x hx, mul_assoc]
    rw [e]
    obtain ⟨hs1, hn1⟩ := conj_theta_le G (m := m x) (wc := wc x) (hwr x) Y
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hm x).1
    have hmm : ‖((m x : GLN) : Mat)‖ * ‖(((m x)⁻¹ : GLN) : Mat)‖ ≤ K * K :=
      mul_le_mul (hm x).1 (hm x).2 (norm_nonneg _) hK0
    have hwn : ‖((wc x : GLN) : Mat)‖ * ‖(((wc x)⁻¹ : GLN) : Mat)‖ ≤ (1 + ε') * (1 - ε')⁻¹ :=
      mul_le_mul (norm_le_one_add_of_sub (hwc x hx)) (norm_inv_le_of_sub h1 (hwc x hx)) (norm_nonneg _)
        (by linarith [norm_nonneg (((wc x : GLN) : Mat) - 1), hwc x hx])
    have hprod : ‖((m x : GLN) : Mat)‖ * ‖(((m x)⁻¹ : GLN) : Mat)‖ *
        (‖((wc x : GLN) : Mat)‖ * ‖(((wc x)⁻¹ : GLN) : Mat)‖) ≤ K * K * ((1 + ε') * (1 - ε')⁻¹) :=
      mul_le_mul hmm hwn (by positivity) (by positivity)
    exact ⟨hs1.trans (mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg _)),
      hn1.trans (mul_le_mul_of_nonneg_right hprod (norm_nonneg _))⟩
  refine ⟨fun μ ν x hp => ?_, fun μ x h6 => ?_⟩
  · rw [hP μ ν x hp]
    have e : (((θ x * plaq V μ ν x * (θ x)⁻¹ : GLN)) : Mat) - 1 = Ad (θ x) ((plaq V μ ν x : Mat) - 1) := by
      unfold Ad
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
    rw [e]
    exact (hfac x hp.1 _).1
  · have hx : x ∈ R := by
      obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, ν ≠ μ := by
        by_cases h : μ = 0
        · exact ⟨1, by rw [h]; decide⟩
        · exact ⟨0, fun e => h e.symm⟩
      exact (h6 ν hν).1.1
    rw [hJ μ x h6]
    exact (hfac x hx _).2

end RetainedSmallField
end CoreLean

end
