module

public import CoreLean.LocalUnitsCovChart2
public import CoreLean.LocalUnitsAverages
public import CoreLean.LocalUnitsCommInputs
public import CoreLean.WalkCubeSF
public import CoreLean.WalkCubeOps
public import CoreLean.WalkVectorDirichletFactors
public import CoreLean.RetainedInteriorStraddling
public import CoreLean.RetainedUnitLatticeStageC

@[expose] public section

/-! # `lem:local-units`(iii): the covariance of `G_□`, `(DPD^*)_□` and `Asop` at the pairs of `𝔔_u`

BALABAN_CORE.tex, proof of `lem:local-units`: the terms are "covariant, by the part (iii) of that theorem, … and, for
complex gauge transformations which map an admissible pair to an admissible pair, by the argument of the paragraph before
`eq:background-covariance`" (l. 17614: the operators at `(𝐔^u, Ad_u𝐉)` are the conjugates of those at `(𝐔, 𝐉)` when
both pairs lie in the domain of the averages). The domain of the averages is given by the cone conditions (`QGood1`,
`QChart`). They are empty at the level `0`; at a level `n ≥ 1` they concern the blocks of the points of `Ω_n`.

* `ConeHyp q U`: the cone conditions at the bonds of the levels `1 ≤ n ≤ j + 1` whose blocks lie in `□̃⁹`; they follow
  from the smallness on `□̃⁹` (`coneHyp_of_smallCfg`, from `qgood1_small`).
* `cubeTR_block_near`, `cubeTR_cone`: the points of the local sequence of `□` above the level `0` lie in
  `Ω_1(□) ⊂ B(c, ρ₀)`, `ρ₀ ≤ 6M_wa_j`, and their blocks in `□̃⁹`; so `ConeHyp` gives the cone conditions of the local
  sequence everywhere.
* `layer_cone`: the cone conditions at the layer bonds of the given sequence whose initial block centre lies in `□̃⁴`.
* `Asop_gauge_chart`, `projPart_gauge_generic`: `Asop` and `Asop − Δ_D` are covariant with the cone conditions at both
  configurations.
* `vectorCubeGreen_gauge`, `vectorCubeProjectionPart_gauge`, `cube_cov_inputs`: the inputs `hGcov`, `hAcov`, `hPcov` of
  `unitU_cov` and `unitV_cov`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The cone conditions near `□`**: `QGood1` at the bonds `(y, μ)` of the levels `1 ≤ n ≤ j + 1` the blocks of whose
ends lie in `□̃⁹`. -/
def ConeHyp (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) : Prop :=
  ∀ n, 1 ≤ n → n ≤ S.k → n ≤ (q.1 : ℕ) + 1 → ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS S) S.mT S.k n)),
    RetainedUnit.blockN S n y ⊆ enl q 9 → RetainedUnit.blockN S n (y + unit _ μ) ⊆ enl q 9 →
    SFCov.QGood1 (hS S) S.mT S.k U n μ y

/-- **`ConeHyp` from the smallness on `□̃⁹`**, with the number `c` of `qgood1_small`. -/
lemma coneHyp_of_smallCfg {G : GaugeGroup N} {c : ℝ}
    (hc : ∀ (T : SeqDom), hS T = hS S → (∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) →
      ∀ (n : ℕ), n ≤ T.k →
      ∀ {j : ℕ} {Q : Set (Site (SequenceAverages.N0 T))} {U0 : Config N (SequenceAverages.N0 T)}
        {B : Form1 N (SequenceAverages.N0 T)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → n ≤ j + 1 →
      RetainedUnit.SmallWith G T j Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 T),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (μ : Fin 4) (y : Site (MultiscaleAverages.nn (hS T) T.mT T.k n)), RetainedUnit.blockN T n y ⊆ Q →
        RetainedUnit.blockN T n (y + unit _ μ) ⊆ Q → SFCov.QGood1 (hS T) T.mT T.k U n μ y)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (q : Cube S hM hR)
    {U : Config N (SequenceAverages.N0 S)} {α α₁ : ℝ} (hα : 0 ≤ α) (hα₁ : 0 ≤ α₁) (hαc : α + α₁ ≤ c)
    (hU : smallCfg G q.1 (enl q 9) U α α₁) : ConeHyp q U := by
  obtain ⟨U0, B, hUB, hSW⟩ := hU
  intro n _ hnk hnj μ y hb0 hb1
  exact hc S rfl hnn n hnk hα hα₁ hαc hnj hSW U hUB μ y hb0 hb1

/-- The cone conditions are empty at the level `0`. -/
lemma qgood1_zero (h m k : ℕ) (U : Config N (MultiscaleAverages.nn h m k 0)) (κ : Fin 4)
    (y : Site (MultiscaleAverages.nn h m k 0)) : SFCov.QGood1 h m k U 0 κ y := trivial

include hme heM in
/-- **The blocks of the points of the local sequence above the level `0` lie in `□̃⁹`**: for `w ∈ Ω_n(□)`, `n ≥ 1`,
and `z ∈ T^{(n)}` within `a_n` of `w`, `n ≤ j + 1` (`layer_le`) and the blocks `Bⁿ(z)`, `Bⁿ(z + a_ne_μ)` lie in `□̃⁹`:
`w ∈ Ω_1(□)` lies within `ρ₀ − 5La₀` of the centre (`rho_zero_ge`), `ρ₀ + 3a₀ ≤ 6M_wa_j` (`rho_zero_add_le`), and the
sites of the blocks lie within `(3/2)a_n + a_n` of `w`, with `a_n ≤ L^{j+1}a₀ ≤ M_wa_j` (`pow_succ_a0_le`). -/
lemma cubeTR_block_near {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (he : 2 ≤ e)
    {n : ℕ} (hn1 : 1 ≤ n) (hnk : n ≤ S.k) {z w : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL n)
    (hw : w ∈ (cubeLoc hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)).Ωl n)
    (hzw : dist z w ≤ sp S.L S.k n) (μ : Fin 4) :
    n ≤ (q.1 : ℕ) + 1 ∧ RetainedUnit.blockN S n (crd S n z) ⊆ enl q 9 ∧
      RetainedUnit.blockN S n (crd S n z + unit _ μ) ⊆ enl q 9 := by
  have hnj : n ≤ (q.1 : ℕ) + 1 := layer_le hM hR hme heM (inD_of_inDdir S hM hR hD hq) hw
  have hw1 : w ∈ (cubeLoc hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)).Ωl 1 :=
    (cubeLoc hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)).toSeqDom.Ω_anti hn1 hw
  have hdw := rho_zero_ge hM hR hme heM (inD_of_inDdir S hM hR hD hq) he hw1
  have hρ := rho_zero_add_le hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)
  have heta := eta_pos (k := S.k) S.Lpos
  have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLe : 0 ≤ (S.L : ℝ) * eta S.L S.k := mul_nonneg hL0 heta.le
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hsp : sp S.L S.k n = (S.L : ℝ) ^ n * SequenceAverages.a0 S := rfl
  have han : sp S.L S.k n ≤ sM S q.1 := by
    rw [hsp]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hnj) ha0.le).trans (pow_succ_a0_le q.1 hM)
  have hwc : dist w (cubeC hM hR (q := q)) ≤ 6 * sM S q.1 := by
    have e6 : (((0 + 5 : ℕ) : ℝ) + 1) = 6 := by norm_num
    rw [e6] at hρ
    linarith
  have hin : ∀ x, dist (S.ef x) z ≤ 3 / 2 * sp S.L S.k n → x ∈ enl q 9 := fun x hx => by
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    have h1 := dist_triangle (S.ef x) z w
    have h2 := dist_triangle (S.ef x) w (cubeC hM hR (q := q))
    push_cast
    linarith
  have hl0 : RetainedGauge.levelPoint S n (crd S n z) = z := RetainedGauge.levelPoint_crd S hnk hz
  have hl1 : RetainedGauge.levelPoint S n (crd S n z + unit _ μ) = z + SequenceIndex.step S n μ := by
    rw [RetainedInteriorStraddling.levelPoint_step S hnk, hl0]
  have hst := RetainedUnit.dist_step_le S n μ z
  have hsp0 := Lattices.sp_pos (k := S.k) S.Lpos n
  refine ⟨hnj, fun x hx => hin x ?_, fun x hx => hin x ?_⟩
  · have hx' : dist (S.ef x) (RetainedGauge.levelPoint S n (crd S n z)) ≤ sp S.L S.k n / 2 := hx
    rw [hl0] at hx'
    linarith
  · have hx' : dist (S.ef x) (RetainedGauge.levelPoint S n (crd S n z + unit _ μ)) ≤ sp S.L S.k n / 2 := hx
    rw [hl1] at hx'
    linarith [dist_triangle (S.ef x) (z + SequenceIndex.step S n μ) z, dist_comm z (z + SequenceIndex.step S n μ)]

include hme heM in
/-- **The cone conditions of the local sequence of `□`** from `ConeHyp`: at every point of `𝐁` and every bond of a
layer of the reblocked local sequence (`cubeTR_block_near`; at the level `0` they are empty). -/
theorem cubeTR_cone {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (he : 2 ≤ e) (hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (hQG : ConeHyp q U) :
    (∀ y : SequenceIndex.BPt (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm),
      SFCov.QChart (hS S) S.mT S.k U y.1.1 (crd S y.1.1 y.1.2)) ∧
    ∀ c : SequenceIndex.LBond (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm),
      SFCov.QGood1 (hS S) S.mT S.k U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) := by
  refine ⟨fun y => ?_, fun c => ?_⟩
  · obtain ⟨⟨n, z⟩, hnk, hzΓ⟩ := y
    rcases Nat.eq_zero_or_pos n with h0 | hn1
    · subst h0
      trivial
    · have hzΩ : z ∈ (cubeLoc hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq)).Ωl n := hzΓ.1.1
      have hzT : z ∈ S.TL n := hzΓ.1.2
      have hzz : dist z z ≤ sp S.L S.k n := by
        rw [dist_self]; exact (Lattices.sp_pos (k := S.k) S.Lpos n).le
      obtain ⟨hnj, hb0, hb1⟩ := cubeTR_block_near hme heM hD hq he hn1 hnk hzT hzΩ hzz 0
      exact SFCov.QChart_of_QGood1 _ _ _ hn2 U n 0 _ (hQG n hn1 hnk hnj 0 (crd S n z) hb0 hb1)
  · obtain ⟨⟨n, z, μ⟩, hnk, hzT, hzΩ, -, -⟩ := c
    rcases Nat.eq_zero_or_pos n with h0 | hn1
    · subst h0
      trivial
    · rcases hzΩ with hzΩ | hzΩ
      · have hzz : dist z z ≤ sp S.L S.k n := by
          rw [dist_self]; exact (Lattices.sp_pos (k := S.k) S.Lpos n).le
        obtain ⟨hnj, hb0, hb1⟩ := cubeTR_block_near hme heM hD hq he hn1 hnk hzT hzΩ hzz μ
        exact hQG n hn1 hnk hnj μ (crd S n z) hb0 hb1
      · obtain ⟨hnj, hb0, hb1⟩ := cubeTR_block_near hme heM hD hq he hn1 hnk hzT hzΩ
          (RetainedUnit.dist_step_le S n μ z) μ
        exact hQG n hn1 hnk hnj μ (crd S n z) hb0 hb1

open BlockFormDirichlet.LayerBump in
/-- **The cone conditions at a layer bond of the given sequence whose initial block centre lies in `□̃⁴`**, from
`ConeHyp`: its level is at most `j + 1` and the ball of the radius `2a_n` about its initial site lies in `□̃⁹`
(`layer_near`), which contains the blocks of its ends. -/
lemma layer_cone {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (hQG : ConeHyp q U) (c : SequenceIndex.LBond S) (hy : (WalkLocal.layerInitialCenter c).1 ∈ enl q 4) :
    SFCov.QGood1 (hS S) S.mT S.k U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1) := by
  obtain ⟨⟨n, z, μ⟩, hc⟩ := c
  obtain ⟨hsc, hball⟩ := layer_near hD hq hRM hmM ⟨(n, z, μ), hc⟩ hy
  have hnk : n ≤ S.k := hc.1
  have hzT : z ∈ S.TL n := hc.2.1
  rcases Nat.eq_zero_or_pos n with h0 | hn1
  · subst h0
    trivial
  · have hsc' : n ≤ (q.1 : ℕ) + 1 := hsc
    have hz0 : S.ef (initialFine S ⟨(n, z, μ), hc⟩) = z := ef_initialFine S _
    have hball' : ∀ x, dist (S.ef x) z ≤ 2 * sp S.L S.k n → x ∈ enl q 9 := fun x hx => hball x (by
      rw [hz0]; exact hx)
    have hl0 : RetainedGauge.levelPoint S n (crd S n z) = z := RetainedGauge.levelPoint_crd S hnk hzT
    have hl1 : RetainedGauge.levelPoint S n (crd S n z + unit _ μ) = z + SequenceIndex.step S n μ := by
      rw [RetainedInteriorStraddling.levelPoint_step S hnk, hl0]
    have hst := RetainedUnit.dist_step_le S n μ z
    have hsp0 := Lattices.sp_pos (k := S.k) S.Lpos n
    refine hQG n hn1 hnk hsc' μ (crd S n z) (fun x hx => hball' x ?_) (fun x hx => hball' x ?_)
    · have hx' : dist (S.ef x) (RetainedGauge.levelPoint S n (crd S n z)) ≤ sp S.L S.k n / 2 := hx
      rw [hl0] at hx'
      linarith
    · have hx' : dist (S.ef x) (RetainedGauge.levelPoint S n (crd S n z + unit _ μ)) ≤ sp S.L S.k n / 2 := hx
      rw [hl1] at hx'
      linarith [dist_triangle (S.ef x) (z + SequenceIndex.step S n μ) z, dist_comm z (z + SequenceIndex.step S n μ)]

variable [NeZero N]

/-- **`Asop(U^u)Ad_uA = Ad_uAsop(U)A`** for `u` with values in `G^c`, with the cone conditions of `Q` at both
configurations at every bond of a layer (`hessOp_gauge`, `Ds1_gauge`, `D0_gauge`, `constraintOp_gauge_chart`). -/
theorem Asop_gauge_chart {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom)
    (hn : ∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l)
    (U : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN)
    (huG : ∀ x, u x ∈ G.complexified) (hgc : GoodBoth T U u) (A : Form1 N (SequenceAverages.N0 T)) :
    WalkLocal.Asop T hG (U.gauge u) (AdF1 u A) = AdF1 u (WalkLocal.Asop T hG U A) := by
  funext μ x
  have h1 : hessOp (PairConcrete.aC T) hG (U.gauge u) (AdF1 u A) = AdF1 u (hessOp (PairConcrete.aC T) hG U A) :=
    SFCov.hessOp_gauge _ hG (PairConcrete.aC_ne T) A U u huG
  have h2 : D0 (PairConcrete.aC T) (U.gauge u) (Ds1 (PairConcrete.aC T) (U.gauge u) (AdF1 u A)) =
      AdF1 u (D0 (PairConcrete.aC T) U (Ds1 (PairConcrete.aC T) U A)) := by
    rw [Ds1_gauge, D0_gauge]
  have h3 := congrFun (congrFun (SFBounds.constraintOp_gauge_chart T U u hn hgc ((1 : ℝ) : ℂ) A) μ) x
  show hessOp (PairConcrete.aC T) hG (U.gauge u) (AdF1 u A) μ x +
      D0 (PairConcrete.aC T) (U.gauge u) (Ds1 (PairConcrete.aC T) (U.gauge u) (AdF1 u A)) μ x +
      SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) ((1 : ℝ) : ℂ)
        (AdF1 u A) μ x =
    Ad (u x) (hessOp (PairConcrete.aC T) hG U A μ x +
      D0 (PairConcrete.aC T) U (Ds1 (PairConcrete.aC T) U A) μ x +
      SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) U ((1 : ℝ) : ℂ) A μ x)
  rw [h1, h2, h3, Ad_add, Ad_add]
  rfl

/-- **`(Asop − Δ_D)(U^u)Ad_uA = Ad_u(Asop − Δ_D)(U)A`** with the cone conditions at both configurations
(`Asop_gauge_chart`, `DeltaAD_gauge_chart`). -/
theorem projPart_gauge_generic {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) (D : Set (Site (SequenceAverages.N0 T)))
    (hn : ∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l)
    (U : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN)
    (huG : ∀ x, u x ∈ G.complexified) (hgc : GoodBoth T U u) (hYc : SFCov.ChartBoth T U u)
    (A : Form1 N (SequenceAverages.N0 T)) :
    (WalkLocal.Asop T hG (U.gauge u) - DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) 1 D
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')) (AdF1 u A) =
      AdF1 u ((WalkLocal.Asop T hG U - DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')) A) := by
  have hΔ := LinearMap.congr_fun (SFBounds.DeltaAD_gauge_chart T hG U u huG hn hgc hYc 1 D
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')) A
  simp only [Module.End.mul_apply, SFCov.AdL1_apply] at hΔ
  rw [LinearMap.sub_apply, LinearMap.sub_apply, Asop_gauge_chart hG T hn U u huG hgc A, hΔ]
  funext μ x
  simp only [AdF1, Pi.sub_apply, Ad_sub]

include hme heM in
/-- **`hGcov`**: `G_□(U^u)Ad_uA = Ad_uG_□(U)A` with the cone conditions of the local sequence at both configurations
(`vectorCubeGreen_eq_GsD`, `GsD_gauge_chart` for the reblocked local sequence). -/
theorem vectorCubeGreen_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (huG : ∀ x, u x ∈ G.complexified)
    (hgc : GoodBoth (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) U u)
    (hYc : SFCov.ChartBoth (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) U u)
    (A : Form1 N (SequenceAverages.N0 S)) :
    vectorCubeGreen hM hR hme heM hD hG (U.gauge u) q (AdF1 u A) =
      AdF1 u (vectorCubeGreen hM hR hme heM hD hG U q A) := by
  rw [vectorCubeGreen_eq_GsD hM hR hme heM hD hG (U.gauge u) hq hm, vectorCubeGreen_eq_GsD hM hR hme heM hD hG U hq hm]
  exact SFBounds.GsD_gauge_chart (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG U u huG hn
    hgc hYc 1 _ _ A

include hme heM in
/-- **`hPcov`**: `(DPD^*)_□(U^u)Ad_uA = Ad_u(DPD^*)_□(U)A` with the cone conditions of the local sequence at both
configurations (`vectorCubeProjectionPart_active`, `projPart_gauge_generic`). -/
theorem vectorCubeProjectionPart_gauge {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (huG : ∀ x, u x ∈ G.complexified)
    (hgc : GoodBoth (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) U u)
    (hYc : SFCov.ChartBoth (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) U u)
    (A : Form1 N (SequenceAverages.N0 S)) :
    vectorCubeProjectionPart hM hR hme heM hD hG (U.gauge u) q (AdF1 u A) =
      AdF1 u (vectorCubeProjectionPart hM hR hme heM hD hG U q A) := by
  have h1 := vectorCubeProjectionPart_active (hG := hG) (hM := hM) (hR := hR) (hme := hme) (heM := heM) (hD := hD)
    (U.gauge u) q hq
  have h2 := vectorCubeProjectionPart_active (hG := hG) (hM := hM) (hR := hR) (hme := hme) (heM := heM) (hD := hD)
    U q hq
  dsimp only at h1 h2
  rw [h1, h2]
  exact projPart_gauge_generic hG (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
    (scalarCubeDir (S := S) hM hR hme heM hD q) hn U u huG hgc hYc A

include hme heM in
/-- **The covariance inputs of `unitU_cov` and `unitV_cov` at a pair of `𝔔_u(□)`**: for `u` with values in `G^c` and
`ConeHyp` at `U` and at `U^u`, the operators `G_□` and `(DPD^*)_□` are covariant (`cubeTR_cone`,
`vectorCubeGreen_gauge`, `vectorCubeProjectionPart_gauge`), and so is `Asop` at the bonds whose stencil meets
`{h_□ ≠ 0}`: their boxes have their initial block centres in `□̃⁴` (`stencil_active_near`,
`layer_center_near_of_box`), where `layer_cone` gives the cone conditions (`Asop_gauge_at`). -/
theorem cube_cov_inputs {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m') (he : 2 ≤ e)
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (huG : ∀ x, u x ∈ G.complexified) (hQU : ConeHyp q U) (hQV : ConeHyp q (U.gauge u)) :
    (∀ A : Form1 N (SequenceAverages.N0 S), vectorCubeGreen hM hR hme heM hD hG (U.gauge u) q (AdF1 u A) =
      AdF1 u (vectorCubeGreen hM hR hme heM hD hG U q A)) ∧
    (∀ (A : Form1 N (SequenceAverages.N0 S)) μ x,
      (∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0) →
      WalkLocal.Asop S hG (U.gauge u) (AdF1 u A) μ x = Ad (u x) (WalkLocal.Asop S hG U A μ x)) ∧
    (∀ (A : Form1 N (SequenceAverages.N0 S)) μ x, hWDir S hM hR hD q x ≠ 0 →
      vectorCubeProjectionPart hM hR hme heM hD hG (U.gauge u) q (AdF1 u A) μ x =
        Ad (u x) (vectorCubeProjectionPart hM hR hme heM hD hG U q A μ x)) := by
  have hn := hn_of_mM S hmM
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => (by omega : 4 * hS S + 2 ≤
    4 * hS S + 4).trans (hn l)
  obtain ⟨hcU, hgU⟩ := cubeTR_cone hme heM hD hq hm he hn2 U hQU
  obtain ⟨hcV, hgV⟩ := cubeTR_cone hme heM hD hq hm he hn2 (U.gauge u) hQV
  have hgc : GoodBoth (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) U u :=
    fun c => ⟨hgU c, hgV c⟩
  have hYc : SFCov.ChartBoth (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) U u :=
    fun y => ⟨hcU y, hcV y⟩
  refine ⟨fun A => vectorCubeGreen_gauge hme heM hD hG hq hm hn U u huG hgc hYc A, fun A μ x ha => ?_,
    fun A μ x _ => congrFun (congrFun (vectorCubeProjectionPart_gauge hme heM hD hG hq hm hn U u huG hgc hYc A) μ) x⟩
  obtain ⟨z, hz, h0⟩ := ha
  have hxc : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 := by
    have h := stencil_active_near hD hML hz h0 (w := x) (by simp [Blocks.dinf, Blocks.cd_zero])
    have hs := sM_pos (S := S) q.1
    linarith
  refine Asop_gauge_at hG hn U u huG A μ x fun c hc => ?_
  have hc' : (x, μ) ∈ SFBounds.Bq S c.scale (BlockFormDirichlet.LayerBump.initialFine S c) c.1.2.2 := hc
  have hxX : x ∈ SFBounds.Xc S c.scale (BlockFormDirichlet.LayerBump.initialFine S c) c.1.2.2 :=
    (Finset.mem_filter.1 hc').2.1
  have hy := layer_center_near_of_box hD hq hRM hmM c hxX hxc
  exact ⟨layer_cone hD hq hRM hmM U hQU c hy, layer_cone hD hq hRM hmM (U.gauge u) hQV c hy⟩

end WalkFamilies
end CoreLean

end
