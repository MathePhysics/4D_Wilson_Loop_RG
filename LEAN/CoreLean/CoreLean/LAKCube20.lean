module

public import CoreLean.LACubeDataRep
public import CoreLean.LAKCube19

@[expose] public section

/-! # The gauges of the cubes of `prop:cube-gauge` in the identity of the functions of corresponding cubes

BALABAN_CORE.tex, `prop:cube-gauge` and the proof of `prop:localised-action`(ii): the potentials are formed with the
gauges of the cubes of `prop:cube-gauge`. `IsCubeGaugeOf Q m hm k C₁₇ g`: the gauge `g` of the cube `k` is that of a chart
`c` of the cube (`g.w = c.w`, `g.h = c.h`), with the decomposition `w = w_rw_c` and the bounds `eq:cube-gauge` of `𝔥` at
every representative, and `e^{ia₀𝔥} = 𝐔₀^w` at the representatives whose derived configuration is a transform fixing the
determining points: the conclusion of `cube_data_rep` (from `CubeGaugeChartStatement` and the covariance of the gauge)
for one cube (`cube_gauge_of`). `hKC_grid_gauge` is `hKC_grid_layer` with the charts, `hgw`, `hgh`, `hdec`, `hb` replaced by
`IsCubeGaugeOf` of the families `gg`, `gg'`.
* `IsCubeGaugeOf`, `cube_gauge_of`, `hKC_grid_gauge`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

/-- **The gauge of a cube of `prop:cube-gauge`** (see the module documentation). -/
def IsCubeGaugeOf {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (m : ℕ) (hm : m + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S m)) {α₀ α₁ : ℝ} (C₁₇ : ℝ) (g : CubeGauge Q m hm k α₀ α₁ (baseSite S m k)) : Prop :=
  ∃ c : CubeChart Q m hm k,
    (∀ q U' A', g.w q U' A' = c.w q U' ∧ g.h q U' A' = c.h q) ∧
    (∀ q U' A', CubePairRep Q (m + 1) hm (cube0 S m k) α₀ α₁ q U' A' →
      ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
        ∀ x ∈ fineSet S (cube0 S m k), g.w q U' A' x = wr x * wc x ∧
          ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁))) ∧
    ∀ q U' A', CubePairRep Q (m + 1) hm (cube0 S m k) α₀ α₁ q U' A' →
      sp S.L S.k (m + 1) * sup1On S (cube4 S m k) (g.h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
      sp S.L S.k (m + 1) ^ 2 * supGradOn S (cube4 S m k) (fun _ _ => 1) (g.h q U' A') ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
      sp S.L S.k (m + 1) ^ 2 * holderGradOn S (cube4 S m k) (m + 1) (fun _ _ => 1) Q.βd (g.h q U' A') ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k)) (fun _ _ => 1)
        (fun _ => 1) (g.h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
      ((∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (∀ y : BPt (derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k)), g' (crd S 0 y.val.2) = 1) ∧
          ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k)) μ →
            cubeDerived Q m hm k q U' μ x = (pairConfig S q).gauge g' μ x) →
        ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k)) μ →
          (pairConfig S q).gauge (cubeTheta g q U' A') μ x = expU ((Complex.I * aC S) • g.h q U' A' μ x))

/-- **Every cube has a gauge of `prop:cube-gauge`** (`cube_data_rep`). -/
theorem cube_gauge_of (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₁₁ C₁₇ : ℝ, 0 < c₁₁ ∧ 0 < C₁₇ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      0 ≤ Q.βd → Q.βd ≤ P₀.βb →
    ∀ (m : ℕ) (hm : m + 1 ≤ S.k) {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
      C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)) ≤ 1 / 2 →
    ∀ (k : Fin 4 → Fin (stepQ S m)), ∃ g : CubeGauge Q m hm k α₀ α₁ (baseSite S m k), IsCubeGaugeOf Q m hm k C₁₇ g := by
  obtain ⟨c₁₁, C₁₇, hc, hC, h⟩ := cube_data_rep G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₁₁, C₁₇, hc, hC, fun S Q a b c d e f f' m hm α₀ α₁ i j l l' k => ?_⟩
  obtain ⟨ch, g, h1, h2, h3⟩ := h S Q a b c d e f f' m hm i j l l' k
  exact ⟨g, ch, h1, h2, h3⟩

end RetainedSmallField

namespace GridMaps

open Lattices WalkFamilies WalkBridge SequenceAverages SequenceIndex RetainedUnit RemainderLocal RetainedSmallField
  PartitionUnity WalkLocal SequenceOperators LatticePaths StepCubes ParamExp RetainedGauge RetainedVariational
  PairConcrete

namespace WGrid

/-- **The functions of corresponding cubes agree at corresponding fields**: the conclusion of `hKC_grid_gauge`, stated for
every grid map. For fixed directions it is `hKC_grid_gauge`; the gauge of a cube is built with an order of the directions,
so that for permuted directions it is a separate assertion on the gauge-invariant functions. -/
def CubeFnsAgree (G : WGrid) {Gg : GaugeGroup N} (hG : Gg.LieInput) (hmM : G.S'.mM = G.S.mM)
      (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
      (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k)
      (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
      (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
      (Y : Finset (Tor (ellT G.T.L G.T.mT))) (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n)
      (Q : PairSetting hG G.S) (Q' : PairSetting hG G.S')
      (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
      (β β' : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
      (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
      (gg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
        CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 α₀ α₁ (baseSite G.S m k.1))
      (gg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
        CubeGauge Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 α₀ α₁ (baseSite G.S' m k.1))
      (Uc U₀ : Config N (SequenceAverages.N0 G.S)) (Fc : Form1 N (SequenceAverages.N0 G.S))
      (Uc' U₀' : Config N (SequenceAverages.N0 G.S')) (Fc' : Form1 N (SequenceAverages.N0 G.S')) (η : ℝ) : Prop :=
    ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) (c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k}) (c' : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k}), (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀ →
      consMap3 hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) = Sum.inr ⟨Fin.last G.n, c'⟩ →
      ∀ H H', cubePK Gg hG G Q Uc η c H → G.Carried (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n)))))) H H' →
      KCube Q' OD' E' β' (Fin.last G.n) c' cZ'
          ((gg' (Fin.last G.n) c').h (restrictPair G.S' (cube0 G.S' (Fin.last G.n) c'.1) Uc' (current (PairConcrete.aC G.S') hG Uc'))
            (RetainedVariational.restrictSupport G.S' (fineSet G.S' (cube0 G.S' (Fin.last G.n) c'.1)) U₀')
            (restrictForm G.S' (cube0 G.S' (Fin.last G.n) c'.1) Fc'))
          (cubeTheta (gg' (Fin.last G.n) c') (restrictPair G.S' (cube0 G.S' (Fin.last G.n) c'.1) Uc' (current (PairConcrete.aC G.S') hG Uc'))
            (RetainedVariational.restrictSupport G.S' (fineSet G.S' (cube0 G.S' (Fin.last G.n) c'.1)) U₀')
            (restrictForm G.S' (cube0 G.S' (Fin.last G.n) c'.1) Fc'))
          (formProj hG H') =
        KCube Q OD E β (Fin.last G.n) c cZ
          ((gg (Fin.last G.n) c).h (restrictPair G.S (cube0 G.S (Fin.last G.n) c.1) Uc (current (PairConcrete.aC G.S) hG Uc))
            (RetainedVariational.restrictSupport G.S (fineSet G.S (cube0 G.S (Fin.last G.n) c.1)) U₀)
            (restrictForm G.S (cube0 G.S (Fin.last G.n) c.1) Fc))
          (cubeTheta (gg (Fin.last G.n) c) (restrictPair G.S (cube0 G.S (Fin.last G.n) c.1) Uc (current (PairConcrete.aC G.S) hG Uc))
            (RetainedVariational.restrictSupport G.S (fineSet G.S (cube0 G.S (Fin.last G.n) c.1)) U₀)
            (restrictForm G.S (cube0 G.S (Fin.last G.n) c.1) Fc))
          (formProj hG H)

/-- **`hKC` of `VpairQ_grid_crit3` at the critical pair of a chart of `lem:layer-pair`, for gauges of `prop:cube-gauge`**
(see the module documentation). -/
theorem hKC_grid_gauge {Gg : GaugeGroup N} {hG : Gg.LieInput} (hGc : IsClosed Gg.mats)
    (hconn : IsConnected (Gg.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a Cct c₀ cdl Cdl : ℝ, 0 < a ∧ 0 < Cct ∧ 0 < c₀ ∧ 0 < cdl ∧ 0 < Cdl ∧
    cdl = (RetainedSmallField.layerPair_ItoV_R Gg hG hGc hconn R₀ hR₀ P₀ hP₀).choose ∧ Cdl = (RetainedSmallField.layerPair_ItoV_R Gg hG hGc hconn R₀ hR₀ P₀ hP₀).choose_spec.choose ∧
    ∀ (G : WGrid) [G.DirFixed] (hmM : G.S'.mM = G.S.mM)
      (hvd : G.τ.isId = false → ∀ μ, ((G.S.L ^ (G.S.mM + G.n) : ℕ) : ℤ) ∣ G.τ.v μ)
      (hdN : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T)
      (hdN' : G.S.L ^ (G.S.mM + G.n) ∣ SequenceAverages.N0 G.T')
      (hTM : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (hTM' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT)
      (hmn : G.S.mM + G.n ≤ G.T.mT + G.T.k) (hmn' : G.S.mM + G.n ≤ G.T'.mT + G.T'.k)
      (hMs : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S.L G.S.mT = M * stepSide G.S m)
      (hMs' : ∀ m ≤ G.n, ∃ M : ℕ, 0 < M ∧ Even M ∧ ellT G.S'.L G.S'.mT = M * stepSide G.S' m)
      (h3s : ∀ m ≤ G.n, 3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T.L G.T.mT ∧
        3 * stepSide (oldSeq G.S G.n) m ≤ ellT G.T'.L G.T'.mT)
      {Y : Finset (Tor (ellT G.T.L G.T.mT))} (hR : YRegion G Y)
      (OD : OldTermData G.S G.n) (OD' : OldTermData G.S' G.n) (hNt : OD'.Nt = OD.Nt)
      (hR27 : 27 ≤ G.S.R) (hΩ2 : G.S.Ω (G.n + 2) = ∅) (hL15 : 15 ≤ G.S.L) (hn1 : 1 ≤ G.n)
      (Q : PairSetting hG G.S) (hmcS : Q.mc ≤ G.S'.mT) (Q' : PairSetting hG G.S')
      (hQ' : Q' = Q.transport G.S' G.hL hmM hmcS)
      (hSL : G.S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hM : 2 * (27 + G.S.L) * G.S.L ^ Q.mc ≤ G.S.L ^ G.S.mM) (hβd : Q.βd ≤ Q.P.βb) (hmc : Q.mc ≤ G.S.mM)
      {αt₀ αt₁ : ℝ} (hα₀ : 0 < αt₀) (hα₁ : 0 < αt₁) (hα₀a : αt₀ ≤ a) (hα₁a : αt₁ ≤ a)
      {αl₀ αl₁ : ℝ} (hαl₀ : 0 < αl₀) (hαl₁ : 0 < αl₁) (hsml : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ cdl)
      {α₀ α₁ : ℝ} (hα₀e : α₀ = 2 * Cdl * (αl₀ + αl₁)) (hα₁e : α₁ = Cdl * αl₁)
      (E : ℕ → TermFamily (N := N) G.S) (E' : ℕ → TermFamily (N := N) G.S')
      (𝒟 : ∀ (_ : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))), Set (PairOn (N := N) G.T X))
      (hE : ∀ (j : ℕ) (X : Set (Tor (ellT G.T.L G.T.mT))) (z : Tor (ellT G.T.L G.T.mT)),
        (OldTerm.triple j X z : OldTerm G.S).Mem OD →
        (∀ x : Site (SequenceAverages.N0 G.T), G.T.ef x ∈ X → G.T.ef x ∈ centreYc G.S G.n G.mw G.hmw G.hC Y) →
        ∀ (hXX : fineSet G.T X ⊆ G.X) (hXX' : G.τ.map '' fineSet G.T X = fineSet G.T' (G.domMap j X))
          (p : PairOn (N := N) G.T X), p ∈ 𝒟 j X →
        E' j (G.domMap j X) (pairPush hXX hXX' p) (G.cellMap z) = E j X p z)
      (hreg : ∀ j, 1 ≤ j → j ≤ G.n → ∃ (E₀ κ : ℝ) (T : OldFamily (S := G.S) Q j αt₀ αt₁ E₀ κ)
        (T' : OldFamily (S := G.S') Q' j αt₀ αt₁ E₀ κ), E j = T.E ∧ E' j = T'.E ∧ ∀ X, T.dom.set X ⊆ 𝒟 j X)
      (β β' : ℕ → ℝ) (hβ : ∀ j, β' j = β j)
      (cZ : ∀ (τ : OldTerm G.S) (hj : τ.scale ≤ G.S.k), ZoneChart G.S Q (box G.S G.n τ) τ.scale hj)
      (cZ' : ∀ (τ : OldTerm G.S') (hj : τ.scale ≤ G.S'.k), ZoneChart G.S' Q' (box G.S' G.n τ) τ.scale hj)
      (gg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
        CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 α₀ α₁ (baseSite G.S m k.1))
      (gg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
        CubeGauge Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 α₀ α₁ (baseSite G.S' m k.1))
      (Uc U₀ : Config N (SequenceAverages.N0 G.S)) (Fc : Form1 N (SequenceAverages.N0 G.S))
      (Uc' U₀' : Config N (SequenceAverages.N0 G.S')) (Fc' : Form1 N (SequenceAverages.N0 G.S'))
      {C₁₇ η : ℝ} (hC₁₇ : 0 ≤ C₁₇) (hη : 0 < η)
      (hx : (G.S.L : ℝ) ^ G.S.mM * (αl₀ + αl₁) ≤ min (c₀ / (3 * Cdl)) (min (1 / (48 * Cdl * (C₁₇ + 1)))
        (1 / (4 * Cct * Cdl * (C₁₇ + 1)))))
      (hηs : η ≤ 1 / (2 * Cct)) (hNtm : 1 ≤ (G.S.L : ℝ) ^ OD.Nt * min αt₀ αt₁)
      -- the gauges of the cubes are gauges of `prop:cube-gauge` (`IsCubeGaugeOf`, `cube_gauge_of`)
      (hgg : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S m) // IsGood G.S m k}),
        IsCubeGaugeOf Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn)) k.1 C₁₇ (gg m k))
      (hgg' : ∀ (m : Fin (G.n + 1)) (k : {k : Fin 4 → Fin (stepQ G.S' m) // IsGood G.S' m k}),
        IsCubeGaugeOf Q' m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt G.hn')) k.1 C₁₇ (gg' m k)),
      -- the chart of `lem:layer-pair` at the critical pair: `U_c`, `U₀`, `F` are its critical configuration, real part, and form
    ∀ (U V : SupportedConfig (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
          (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27) Q.P.m₁ Q.m₁_le
          (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn
            hmc hR27) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y)
          G.hn hmc hR27) Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
            (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27) Q.m₁_le)) ⁻¹' centreYc G.S G.n G.mw G.hmw G.hC Y) N)
      (A' : supportBondSet (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
          (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27) Q.P.m₁ Q.m₁_le
          (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn
            hmc hR27) Q.m₁_le))
        (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y)
          G.hn hmc hR27) Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
            (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27) Q.m₁_le)) ⁻¹' centreYc G.S G.n G.mw G.hmw G.hC Y) → Mat),
      (∀ b, U b ∈ Gg.carrier) → (∀ b, A' b ∈ Gg.lieC) → V = supportMove U A' →
      (∀ i ≤ G.n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
          (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27) Q.P.m₁ Q.m₁_le
          (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn
            hmc hR27) Q.m₁_le)) ⁻¹' (centreYc G.S G.n G.mw G.hmw G.hC Y ∩ G.S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue _ _ U) μ ν x : Mat) - 1) ≤ αl₀ * (a0 G.S / sp G.S.L G.S.k i) ^ 2) →
      (∀ i ≤ G.n + 1, ∀ b, b.val ∈ supportBondSet (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
          (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27) Q.P.m₁ Q.m₁_le
          (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn
            hmc hR27) Q.m₁_le))
          (SeqDom.ef (retainedBaseReblock (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y)
            G.hn hmc hR27) Q.P.m₁ Q.m₁_le (retained_base_cells (S := localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1)
              (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27) Q.m₁_le)) ⁻¹'
            (centreYc G.S G.n G.mw G.hmw G.hC Y ∩ G.S.Ω i)) →
        sp G.S.L G.S.k i * ‖A' b‖ ≤ αl₁) →
    ∀ (d : SupportChart hG (localisedSeq G.S Q.P.m₁ Q.mc (G.n + 1) (centreYc G.S G.n G.mw G.hmw G.hC Y) G.hn hmc hR27)
        Q.P Q.m₁_le (centreYc G.S G.n G.mw G.hmw G.hC Y) U V),
      Uc = d.critical → U₀ = supportedConfigValue _ _ d.U₀ → Fc = d.field →
      -- the data of the second setting are those of the first, carried (`cubeRep_transported`)
    ∀ (hUcX : ∀ y ∈ G.X, ∀ μ, Uc' μ (G.τ.map y) = Uc μ y) (hU₀X : ∀ y ∈ G.X, ∀ μ, U₀' μ (G.τ.map y) = U₀ μ y)
      (hFX : ∀ y ∈ G.X, ∀ μ, Fc' μ (G.τ.map y) = Fc μ y)
      (hT2 : G.T'.ef ⁻¹' tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2
          (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) =
        G.τ.map '' (G.T.ef ⁻¹' tildeNeg G.T (piSide (S := G.T) G.S.mM G.n) 2 (centreYc G.S G.n G.mw G.hmw G.hC Y)))
      (hdd : ∀ c' : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k},
        cube0 G.S' G.n c'.1 ⊆ tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) →
        DerivedHypotheses G.S' hG Q'.P Q'.mc (G.n + 1) hjk' Q'.mc_le Q'.m₁_le (cube0 G.S' G.n c'.1)
          (supportedConfigValue G.S' (fineSet G.S' (cube0 G.S' G.n c'.1)) (cubeCritU G.S' G.n U₀' c'.1))
          (pairConfig G.S' (cubeCritQ hG G.S' G.n Uc' c'.1)))
      (hdp : ∀ c' : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k},
        cube0 G.S' G.n c'.1 ⊆ tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) →
        ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet G.S' (tildeNeg G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (G.n + 1 - 1)) 2
          (cube0 G.S' G.n c'.1))) μ ν x →
        hs ((plaq (derivedMinimiser G.S' hG Q'.P Q'.mc (G.n + 1) hjk' Q'.mc_le Q'.m₁_le (cube0 G.S' G.n c'.1)
          (supportedConfigValue G.S' (fineSet G.S' (cube0 G.S' G.n c'.1)) (cubeCritU G.S' G.n U₀' c'.1))
          (pairConfig G.S' (cubeCritQ hG G.S' G.n Uc' c'.1))) μ ν x : Mat) - 1) ≤
          α₀ * (SequenceAverages.a0 G.S' / sp G.S'.L G.S'.k (G.n + 1)) ^ 2)
      (hdc : ∀ c' : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k},
        cube0 G.S' G.n c'.1 ⊆ tildeNeg G.T' (piSide (S := G.T') G.S'.mM G.n) 2 (centreYc G.S' G.n G.mw G.hmw' G.hC' (Y.image G.cellMap)) →
        ∀ μ x, x ∈ bondsOf (fineSet G.S' (tildeNeg G.S' (gridSide G.S' (G.S'.L ^ G.S'.mM) (G.n + 1 - 1)) 2
          (cube0 G.S' G.n c'.1))) μ →
        sp G.S'.L G.S'.k (G.n + 1) ^ 3 * ‖current (PairConcrete.aC G.S') hG (derivedMinimiser G.S' hG Q'.P Q'.mc (G.n + 1)
          hjk' Q'.mc_le Q'.m₁_le (cube0 G.S' G.n c'.1)
          (supportedConfigValue G.S' (fineSet G.S' (cube0 G.S' G.n c'.1)) (cubeCritU G.S' G.n U₀' c'.1))
          (pairConfig G.S' (cubeCritQ hG G.S' G.n Uc' c'.1))) μ x‖ ≤ α₀),
    ∀ Y₀ (hY₀ : Y₀ ∈ (lat_piSide_finite (S := G.T) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells G.S G.n G.mw G.hmw G.hC hmn Y₀ = Y)) (c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k}) (c' : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k}), (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) ∈ F3 G.S G.n G.mw G.hmw G.hC hmn Y₀ →
      consMap3 hmM hvd hdN hdN' hMs hMs' (hsm11_of G hTM) (hsm11_of' G hmM hTM') (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n) = Sum.inr ⟨Fin.last G.n, c'⟩ →
      ∀ H H', cubePK Gg hG G Q Uc η c H → G.Carried (ZSigma G.hD G.S.mM G.n (centreYc G.S G.n G.mw G.hmw G.hC (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) (finT (liftF (centreSigma0 G.S G.n G.mw G.hmw G.hC hmn (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n))) (Y₀ \ (consCc G.S G.n G.mw G.hmw G.hC hmn (Sum.inr ⟨Fin.last G.n, c⟩ : ConsIdx G.S G.n)))))) H H' →
      KCube Q' OD' E' β' (Fin.last G.n) c' cZ'
          ((gg' (Fin.last G.n) c').h (restrictPair G.S' (cube0 G.S' (Fin.last G.n) c'.1) Uc' (current (PairConcrete.aC G.S') hG Uc'))
            (RetainedVariational.restrictSupport G.S' (fineSet G.S' (cube0 G.S' (Fin.last G.n) c'.1)) U₀')
            (restrictForm G.S' (cube0 G.S' (Fin.last G.n) c'.1) Fc'))
          (cubeTheta (gg' (Fin.last G.n) c') (restrictPair G.S' (cube0 G.S' (Fin.last G.n) c'.1) Uc' (current (PairConcrete.aC G.S') hG Uc'))
            (RetainedVariational.restrictSupport G.S' (fineSet G.S' (cube0 G.S' (Fin.last G.n) c'.1)) U₀')
            (restrictForm G.S' (cube0 G.S' (Fin.last G.n) c'.1) Fc'))
          (formProj hG H') =
        KCube Q OD E β (Fin.last G.n) c cZ
          ((gg (Fin.last G.n) c).h (restrictPair G.S (cube0 G.S (Fin.last G.n) c.1) Uc (current (PairConcrete.aC G.S) hG Uc))
            (RetainedVariational.restrictSupport G.S (fineSet G.S (cube0 G.S (Fin.last G.n) c.1)) U₀)
            (restrictForm G.S (cube0 G.S (Fin.last G.n) c.1) Fc))
          (cubeTheta (gg (Fin.last G.n) c) (restrictPair G.S (cube0 G.S (Fin.last G.n) c.1) Uc (current (PairConcrete.aC G.S) hG Uc))
            (RetainedVariational.restrictSupport G.S (fineSet G.S (cube0 G.S (Fin.last G.n) c.1)) U₀)
            (restrictForm G.S (cube0 G.S (Fin.last G.n) c.1) Fc))
          (formProj hG H) := by
  obtain ⟨a, Cct, c₀, cdl, Cdl, ha, hCct, hc₀, hcdl, hCdl, hcdlE, hCdlE, hK⟩ := hKC_grid_layer (hG := hG) hGc hconn hN R₀ hR₀ P₀ hP₀
  refine ⟨a, Cct, c₀, cdl, Cdl, ha, hCct, hc₀, hcdl, hCdl, hcdlE, hCdlE, ?_⟩
  intro G _ hmM hvd hdN hdN' hTM hTM' hmn hmn' hMs hMs' h3s Y hR OD OD' hNt hR27 hΩ2 hL15 hn1 Q hmcS Q' hQ' hSL hSame
    hϱ hM hβd hmc αt₀ αt₁ hα₀ hα₁ hα₀a hα₁a αl₀ αl₁ hαl₀ hαl₁ hsml α₀ α₁ hα₀e hα₁e E E' 𝒟 hE hreg β β' hβ cZ cZ' gg gg'
    Uc U₀ Fc Uc' U₀' Fc' C₁₇ η hC₁₇ hη hx hηs hNtm hgg hgg'
  choose ch hch using fun c : {k : Fin 4 → Fin (stepQ G.S (Fin.last G.n)) // IsGood G.S (Fin.last G.n) k} =>
    hgg (Fin.last G.n) c
  choose ch' hch' using fun c : {k : Fin 4 → Fin (stepQ G.S' (Fin.last G.n)) // IsGood G.S' (Fin.last G.n) k} =>
    hgg' (Fin.last G.n) c
  exact hK G hmM hvd hdN hdN' hTM hTM' hmn hmn' hMs hMs' h3s hR OD OD' hNt hR27 hΩ2 hL15 hn1 Q hmcS Q' hQ' hSL hSame
    hϱ hM hβd hmc hα₀ hα₁ hα₀a hα₁a hαl₀ hαl₁ hsml hα₀e hα₁e E E' 𝒟 hE hreg β β' hβ cZ cZ' gg gg' Uc U₀ Fc Uc' U₀' Fc'
    ch ch' (fun c q U A' => ((hch c).1 q U A').1) (fun c q U A' => ((hch c).1 q U A').2)
    (fun c q U A' => ((hch' c).1 q U A').1) (fun c q U A' => ((hch' c).1 q U A').2) hC₁₇ hη hx hηs hNtm
    (fun c => (hch c).2.1)
    (fun c q U' A' hq => ⟨((hch c).2.2 q U' A' hq).1, ((hch c).2.2 q U' A' hq).2.1,
      ((hch c).2.2 q U' A' hq).2.2.2.2⟩)

end WGrid
end GridMaps
end CoreLean
