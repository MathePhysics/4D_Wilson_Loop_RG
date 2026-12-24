module

public import CoreLean.RetainedStepBackground
public import CoreLean.RetainedInteriorStraddling
public import CoreLean.RetainedUnitForm
public import CoreLean.WalkVectorDirichletScaledWeight

@[expose] public section

/-! # The family of settings of a step (J7.4 of `SECTION10_PLAN.md`)

The data of a step with the field `W` on the bonds `𝖼(𝒪)` of the layer `Γ_{n+1}`: the bonds of `𝖼(𝒪)` as bonds of the
layers of the sequence, and the data `dataWith V W`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational RetainedInteriorStraddling
open RelativeAverage AverageHolo MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Level[" S "," j "]" => Site (MultiscaleAverages.nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- A bond of `𝖼(𝒪)` is a bond of the layer `Γ_{n+1}` of the sequence, when `Ω_{n+2} = ∅`. -/
theorem isLayerBond_of_cO (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅)
    (c : Fin 4 × Level[S,n + 1]) (hc : c ∈ cO S n) :
    IsLayerBond S (n + 1, levelPoint S (n + 1) c.2, c.1) := by
  have hk : n + 1 ≤ S.k := hn
  refine ⟨hk, levelPoint_mem_lattice S hk c.2, ?_, ?_, ?_⟩
  · rcases hc with h | h
    · exact Or.inl h
    · right
      rw [← levelPoint_step S hk c.2 c.1]
      exact h
  · simp [hΩ2]
  · simp [hΩ2]

/-- The bond of the layers of a bond of `𝖼(𝒪)`. -/
def cBond (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (c : {c // c ∈ cO S n}) : LBond S :=
  ⟨(n + 1, levelPoint S (n + 1) c.1.2, c.1.1), isLayerBond_of_cO S hn hΩ2 c.1 c.2⟩

open Classical in
/-- **The data of the step with the field `W` on the layer `Γ_{n+1}`**: `W` on the bonds of `𝖼(𝒪)`, regarded as bonds
of the layers, and `V` on the other bonds of the layers. -/
def dataWith (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (V : LBond S → GLN)
    (W : {c // c ∈ cO S n} → GLN) : LBond S → GLN := fun b =>
  if h : ∃ c, cBond S hn hΩ2 c = b then W h.choose else V b

theorem cBond_injective (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) :
    Function.Injective (cBond S hn hΩ2) := by
  intro c c' h
  have h1 : levelPoint S (n + 1) c.1.2 = levelPoint S (n + 1) c'.1.2 := congrArg (fun b => b.1.2.1) h
  have h2 : c.1.1 = c'.1.1 := congrArg (fun b => b.1.2.2) h
  have hk : n + 1 ≤ S.k := hn
  have h3 : c.1.2 = c'.1.2 := by
    rw [← levelCoordinates S hk c.1.2, ← levelCoordinates S hk c'.1.2, h1]
  exact Subtype.ext (Prod.ext h2 h3)

theorem dataWith_cBond (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (V : LBond S → GLN)
    (W : {c // c ∈ cO S n} → GLN) (c : {c // c ∈ cO S n}) :
    dataWith S hn hΩ2 V W (cBond S hn hΩ2 c) = W c := by
  have h : ∃ c', cBond S hn hΩ2 c' = cBond S hn hΩ2 c := ⟨c, rfl⟩
  simp only [dataWith, dif_pos h]
  exact congrArg W (cBond_injective S hn hΩ2 h.choose_spec)

theorem dataWith_of_not (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (V : LBond S → GLN)
    (W : {c // c ∈ cO S n} → GLN) (b : LBond S) (hb : ∀ c, cBond S hn hΩ2 c ≠ b) :
    dataWith S hn hΩ2 V W b = V b := by
  simp only [dataWith, dif_neg (not_exists.mpr hb)]

/-- **The deviation of the data with `W` from those with `W₀`** (J7.4b): `B(b) = (1/i) log(D_W(b) D_{W₀}(b)⁻¹)`. -/
def devB (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (V : LBond S → GLN)
    (W₀ W : {c // c ∈ cO S n} → GLN) : LBond S → Matrix (Fin N) (Fin N) ℂ := fun b =>
  (1 / Complex.I : ℂ) • LogM ((dataWith S hn hΩ2 V W b * (dataWith S hn hΩ2 V W₀ b)⁻¹ : GLN) :
    Matrix (Fin N) (Fin N) ℂ)

/-- Where the quotients are within `1` of `id`, the data with `W` are the moved data of those with `W₀`. -/
theorem moved_devB (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (V : LBond S → GLN)
    (W₀ W : {c // c ∈ cO S n} → GLN)
    (hW : ∀ b, ‖((dataWith S hn hΩ2 V W b * (dataWith S hn hΩ2 V W₀ b)⁻¹ : GLN) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1) :
    retainedBackgroundMovedData (dataWith S hn hΩ2 V W₀) (devB S hn hΩ2 V W₀ W) = dataWith S hn hΩ2 V W := by
  funext b
  apply Units.ext
  have h := exp_LogM (hW b)
  simp only [Units.val_mul] at h
  simp only [retainedBackgroundMovedData, devB, Units.val_mul, expU_val]
  rw [smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, h, mul_assoc, Units.inv_mul, mul_one]

/-- The deviation vanishes at `W₀`. -/
theorem devB_self (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (V : LBond S → GLN)
    (W₀ : {c // c ∈ cO S n} → GLN) : devB S hn hΩ2 V W₀ W₀ = 0 := by
  funext b
  simp only [devB, mul_inv_cancel, Units.val_one, CoreLean.LogM_one, smul_zero, Pi.zero_apply]

/-- The deviation is continuous in `W` at `W₀`. -/
theorem continuousAt_devB (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (V : LBond S → GLN)
    (W₀ : {c // c ∈ cO S n} → GLN) : ContinuousAt (devB S hn hΩ2 V W₀) W₀ := by
  rw [continuousAt_pi]
  intro b
  have hData : Continuous fun W : {c // c ∈ cO S n} → GLN =>
      ((dataWith S hn hΩ2 V W b * (dataWith S hn hΩ2 V W₀ b)⁻¹ : GLN) : Matrix (Fin N) (Fin N) ℂ) := by
    by_cases h : ∃ c, cBond S hn hΩ2 c = b
    · simp only [dataWith, dif_pos h]
      exact Units.continuous_val.comp ((continuous_apply _).mul continuous_const)
    · simp only [dataWith, dif_neg h]
      exact continuous_const
  have hLog : ContinuousAt (LogM (N := N)) (1 : Matrix (Fin N) (Fin N) ℂ) :=
    (analyticOnNhd_LogM (N := N) 1 (by simp)).continuousAt
  exact (continuousAt_const (y := (1 / Complex.I : ℂ))).smul
    (hLog.comp_of_eq (hData.continuousAt (x := W₀)) (by simp))

/-- The data with `W` agree with `V` on the bonds of the layers of a scale other than `n + 1`. -/
theorem dataWith_of_scale_ne (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (V : LBond S → GLN)
    (W : {c // c ∈ cO S n} → GLN) (b : LBond S) (hb : b.scale ≠ n + 1) :
    dataWith S hn hΩ2 V W b = V b :=
  dataWith_of_not S hn hΩ2 V W b fun c hc => hb (by rw [← hc]; rfl)

/-- **The fixed field of the step does not depend on `W`**: the configuration of the layer `n` of the data with `W`
is that of `V`. -/
theorem layerConfig_dataWith (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (V : LBond S → GLN)
    (W : {c // c ∈ cO S n} → GLN) : layerConfig S (dataWith S hn hΩ2 V W) n = layerConfig S V n := by
  funext μ x
  simp only [layerConfig]
  split_ifs with hq
  · exact dataWith_of_scale_ne S hn hΩ2 V W _ (by change n ≠ n + 1; omega)
  · rfl

/-- **J7.5, the averages of the step**: a configuration with the data with `W` has, at the bonds `c` of `𝖼(𝒪)`, the
averages `M(V^{(n)})(c) = W(c)`. -/
theorem avgM_averaged_of_fibre {G : GaugeGroup N} (S : SeqDom) {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅)
    (V : LBond S → GLN) (W : {c // c ∈ cO S n} → GLN) (U : Config N (SequenceAverages.N0 S))
    (hU : U ∈ DataFibre S G (dataWith S hn hΩ2 V W)) (c : {c // c ∈ cO S n}) :
    avgM (averaged S U n) (up (hS S) S.mT S.k n c.1.2) c.1.1 (hS S) = W c := by
  have hk : n + 1 ≤ S.k := hn
  rw [(Mcfg_LogM (hS S) S.mT S.k n (averaged S U n) c.1.1 c.1.2).symm]
  have h1 : layerData S U (cBond S hn hΩ2 c) = averaged S U (n + 1) c.1.1 c.1.2 := by
    simp only [layerData, cBond, LBond.scale]
    rw [levelCoordinates S hk c.1.2]
  rw [← dataWith_cBond S hn hΩ2 V W c]
  change averaged S U (n + 1) c.1.1 c.1.2 = _
  rw [← h1, hU.2]

/-! ### J7.4e: the units of the old sequence are at most those of the new one -/

theorem sc_oldSeq_le (S : SeqDom) (n : ℕ) (x : Site (SequenceAverages.N0 S)) :
    (oldSeq S n).toDomSeq.sc x ≤ S.toDomSeq.sc x := by
  classical
  unfold Blocks.DomSeq.sc
  refine Nat.findGreatest_mono_left (fun j hj => ?_) _
  change S.ef x ∈ (if j ≤ n then S.Ω j else ∅) at hj
  change S.ef x ∈ S.Ω j
  split_ifs at hj with h
  · exact hj
  · exact absurd hj (Set.notMem_empty _)

theorem vectorBlockSpacing_oldSeq_le (S : SeqDom) (n : ℕ) (x : Site (SequenceAverages.N0 S)) :
    WalkLocal.vectorBlockSpacing (oldSeq S n) x ≤ WalkLocal.vectorBlockSpacing S x := by
  unfold WalkLocal.vectorBlockSpacing
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (sc_oldSeq_le S n x)) (SequenceAverages.a0_pos S).le

/-- The norms of the order `σ ≤ 0` of the old sequence are at most those of the new one. -/
theorem landauValueNorm_oldSeq_le (S : SeqDom) (n : ℕ) {ι : Type*} [Finite ι] {σ : ℝ} (hσ : σ ≤ 0)
    (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    WalkLocal.landauValueNorm (S := oldSeq S n) (fun _ => 1) σ f ≤
      WalkLocal.landauValueNorm (S := S) (fun _ => 1) σ f := by
  unfold WalkLocal.landauValueNorm
  have hfin : Set.Finite {t | ∃ i x, t = WalkLocal.landauSiteWeight (S := S) (fun _ => 1) x *
      WalkLocal.vectorBlockSpacing S x ^ (-σ) * ‖f i x‖} := by
    refine (Set.finite_range (fun p : ι × Site (SequenceAverages.N0 S) =>
      WalkLocal.landauSiteWeight (S := S) (fun _ => 1) p.2 *
        WalkLocal.vectorBlockSpacing S p.2 ^ (-σ) * ‖f p.1 p.2‖)).subset ?_
    rintro t ⟨i, x, rfl⟩
    exact ⟨(i, x), rfl⟩
  refine Real.sSup_le (fun t ht => ?_) (Real.sSup_nonneg fun t ht => ?_)
  · obtain ⟨i, x, rfl⟩ := ht
    refine le_trans ?_ (le_csSup hfin.bddAbove ⟨i, x, rfl⟩)
    simp only [WalkLocal.landauSiteWeight, one_mul]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (WalkLocal.vectorBlockSpacing_pos _ x).le
      (vectorBlockSpacing_oldSeq_le S n x) (by linarith)) (norm_nonneg _)
  · obtain ⟨i, x, rfl⟩ := ht
    simp only [WalkLocal.landauSiteWeight, one_mul]
    exact mul_nonneg (Real.rpow_nonneg (WalkLocal.vectorBlockSpacing_pos _ x).le _) (norm_nonneg _)

/-- **The field norm of the old sequence is at most that of the new one** (J7.4e). -/
theorem landauFieldNorm_oldSeq_le (S : SeqDom) (n : ℕ) (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    WalkLocal.landauFieldNorm (S := oldSeq S n) U (fun _ => 1) A ≤
      WalkLocal.landauFieldNorm (S := S) U (fun _ => 1) A := by
  unfold WalkLocal.landauFieldNorm
  exact max_le_max (landauValueNorm_oldSeq_le S n (by norm_num) _)
    (landauValueNorm_oldSeq_le S n (by norm_num) _)

/-- **J7.4e, the layer data of the old sequence at the moved minimiser are holomorphic in the data**: for the
configurations `(e^{ia₀φ(D)}U)^{w_D}` with `φ` and `w` holomorphic at `B`, the layer data of `oldSeq S n` are
holomorphic at `B`, by `retained_background_moved_layer_analytic` for `oldSeq S n` and the covariance of the layer
data (`layerData_gauge`). -/
theorem oldSeq_layer_analytic {G : GaugeGroup N} [NeZero N] (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom), S.L = L → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      4 * S.L ≤ S.R * S.L ^ S.mM → ∀ (n : ℕ) (U : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U → ∀ ε : ℝ, 0 ≤ ε → ε ≤ r →
      (∀ j ≤ n, BlockHolonomies.PlaqBoundHS U (S.toDomSeq.Ω j) (ε * (SequenceAverages.a0 S / sp S.L S.k j)^2)) →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (φ : E → Form1 N (SequenceAverages.N0 S))
        (w : E → Site (SequenceAverages.N0 S) → GLN) (B : E), AnalyticAt ℂ φ B →
      (∀ x, AnalyticAt ℂ (fun D => (w D x : Matrix (Fin N) (Fin N) ℂ)) B) →
      WalkLocal.landauFieldNorm (S := S) U (fun _ => 1) (φ B) ≤ r →
      ∀ c : LBond (oldSeq S n), AnalyticAt ℂ (fun D =>
        (layerData (oldSeq S n) ((moveC U (PairConcrete.aC S • φ D)).gauge (w D)) c :
          Matrix (Fin N) (Fin N) ℂ)) B := by
  obtain ⟨r, hr, hM⟩ := retained_background_moved_layer_analytic G hGc L hL
  refine ⟨r, hr, ?_⟩
  intro S hSL hgeo hRM n U hU ε hε hεr hP E _ _ φ w B hφ hw hnorm c
  have hM' := hM (oldSeq S n) hSL hgeo hRM U hU ε hε hεr (fun j hj => by
      intro μ ν x hx
      by_cases hjn : j ≤ n
      · have hset : (oldSeq S n).toDomSeq.Ω j = S.toDomSeq.Ω j := by
          ext z
          change S.ef z ∈ (if j ≤ n then S.Ω j else ∅) ↔ S.ef z ∈ S.Ω j
          rw [if_pos hjn]
        rw [hset] at hx
        exact hP j hjn μ ν x hx
      · exfalso
        have h0 := hx.1
        change S.ef x ∈ (if j ≤ n then S.Ω j else ∅) at h0
        rw [if_neg hjn] at h0
        exact Set.notMem_empty _ h0)
    (φ B) ((landauFieldNorm_oldSeq_le S n U (φ B)).trans hnorm) c
  have hcomp := hM'.comp hφ
  let x := crd S 0 c.val.2.1
  let y := crd S 0 ((oldSeq S n).bend c.scale c.val.2.1 c.val.2.2)
  have hEq (D : E) : (layerData (oldSeq S n) ((moveC U (PairConcrete.aC S • φ D)).gauge (w D)) c :
      Matrix (Fin N) (Fin N) ℂ) =
      (w D x : Matrix (Fin N) (Fin N) ℂ) *
        (layerData (oldSeq S n) (moveC U (PairConcrete.aC S • φ D)) c : Matrix (Fin N) (Fin N) ℂ) *
        ((w D y)⁻¹ : GLN).val := by
    have h := layerData_gauge (oldSeq S n) (moveC U (PairConcrete.aC S • φ D)) (w D)
    exact (congrArg (fun F => ((F c : GLN) : Matrix (Fin N) (Fin N) ℂ)) h).trans rfl
  simp only [hEq]
  exact ((hw x).fun_mul hcomp).fun_mul (inv_analyticAt (hw y))

/-- **J7.5(a), the data of the step for `W`**: regular data have a `StepData`, with the minimiser in the axial gauge of
`exists_axial_minimiser`. -/
theorem exists_stepData {G : GaugeGroup N} [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hG : G.LieInput) (S : SeqDom) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {aV0 aV1 B₃ εBF ε : ℝ} (D₀ : LBond S → GLN)
    (hGauge : RetainedMinimalOrbitGaugeAt hG S aV0) (haV0 : 0 ≤ aV0) (hεV : B₃ * ε ≤ aV0)
    (hExist : ∃ U : Config N (SequenceAverages.N0 S), RegularField S hG U (B₃ * ε) ∧ MinimalField S hG aV0 D₀ U ∧
      CriticalField S hG U ∧ ∀ W : Config N (SequenceAverages.N0 S), W ∈ DataFibre S G D₀ →
        RegularField S hG W aV0 → CriticalField S hG W →
        ∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧
          RetainedAxialRepresentative.FixesDetermining S u ∧ W = U.gauge u)
    (hε0 : 0 ≤ ε) (hεBF : ε ≤ εBF) (hsmall : 4 * B₃ * ε ≤ aV1) (hDG : ∀ c, D₀ c ∈ G.carrier)
    (hReg : RegularData S D₀ ε) :
    ∃ D : StepData hG S aV0 aV1 B₃ εBF, D.V = D₀ ∧ D.ε₁ = ε := by
  obtain ⟨U, hRegU, hMin, hCrit, hAx⟩ := exists_axial_minimiser hGc hconn hG S hRM D₀ hGauge hεV haV0 hExist
  exact ⟨⟨D₀, ε, hε0, hεBF, hsmall, hDG, hReg, U, hRegU, hMin, hCrit, hAx⟩, rfl, rfl⟩

/-- **J7.5(b), the minimiser of the step for `W` is the moved minimiser**: by the uniqueness clause of the
background field among the critical, regular configurations in the axial gauge of `U₀`. -/
theorem stepU_eq_moved {G : GaugeGroup N} [NeZero N] (S : SeqDom) (hG : G.LieInput) {aV0 : ℝ}
    (VB : LBond S → GLN) (U₀ Wc UW : Config N (SequenceAverages.N0 S))
    (hU₀ : ∀ p : BPt S, RetainedGaugedBound.AxialOnBlock S p U₀)
    (huniq : ∀ W' : Config N (SequenceAverages.N0 S), W' ∈ DataFibre S G VB → RegularField S hG W' aV0 →
      CriticalField S hG W' → InAxialGauge S .mean U₀ W' → W' = Wc)
    (hMin : MinimalField S hG aV0 VB UW) (hC : CriticalField S hG UW)
    (hAx : ∀ p : BPt S, RetainedGaugedBound.AxialOnBlock S p UW) : UW = Wc :=
  huniq UW hMin.1 hMin.2.1 hC (inAxialGauge_of_axialOnBlock S U₀ UW hU₀ hAx)

/-- **J7.5(b), the clause of the background field**: at a real `B` of the ball, a minimal, critical configuration in
the axial gauge for the moved data is the moved minimiser `(e^{ia₀φ(B)}U₀)^{w_B}`. -/
theorem moved_rep_of_clause {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) {T : SeqDom}
    {U₀ : Config N (SequenceAverages.N0 T)} {α₀ a₄ B_H C₆ : ℝ}
    (d : WalkLocal.RetainedCriticalSolutionData hG U₀ α₀ a₄ B_H C₆) (V₀ : LBond T → GLN)
    {ε aV0 C_d C_d' Ccf B₆ B₆' δ₂ βb : ℝ}
    (hAt : RetainedBackgroundFieldAt d V₀ ε aV0 C_d C_d' Ccf B₆ B₆' δ₂ βb)
    (B : LBond T → Matrix (Fin N) (Fin N) ℂ) (hBlie : ∀ c, B c ∈ G.lie) (hBsmall : ‖B‖ ≤ C_d * ε)
    (hU₀ : ∀ p : BPt T, RetainedGaugedBound.AxialOnBlock T p U₀) (UW : Config N (SequenceAverages.N0 T))
    (hMin : MinimalField T hG aV0 (retainedBackgroundMovedData V₀ B) UW) (hC : CriticalField T hG UW)
    (hAx : ∀ p : BPt T, RetainedGaugedBound.AxialOnBlock T p UW) :
    UW = (moveC U₀ (PairConcrete.aC T • retainedBackgroundSolution d V₀ B)).gauge
      (principalAdmissibleTransformation T .mean U₀
        (moveC U₀ (PairConcrete.aC T • retainedBackgroundSolution d V₀ B))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hReal, -⟩ := hAt.2.2 B (fun c => CoreLean.GaugeGroup.lie_subset_lieC (hBlie c)) hBsmall
  obtain ⟨-, -, -, -, -, huniq⟩ := hReal hBlie
  exact stepU_eq_moved T hG _ U₀ _ UW hU₀ huniq hMin hC hAx

/-- **J7.5(b), the eventual representation**: near `W₀` within `𝒲`, the minimiser of the step for `W` is the moved
minimiser at the deviation `devB W₀ W`. -/
theorem eventually_moved_rep {G : GaugeGroup N} [NeZero N] (hGc : IsClosed G.mats) (hG : G.LieInput)
    (T : SeqDom) {n : ℕ} (hn : n < T.k) (hΩ2 : T.Ω (n + 2) = ∅) (V : LBond T → GLN)
    (W₀ : {c // c ∈ cO T n} → GLN) (𝒲 : Set ({c // c ∈ cO T n} → GLN)) (hW₀ : W₀ ∈ 𝒲)
    {U₀ : Config N (SequenceAverages.N0 T)} {α₀ a₄ B_H C₆ : ℝ}
    (d : WalkLocal.RetainedCriticalSolutionData hG U₀ α₀ a₄ B_H C₆)
    {ε aV0 C_d C_d' Ccf B₆ B₆' δ₂ βb : ℝ}
    (hAt : RetainedBackgroundFieldAt d (dataWith T hn hΩ2 V W₀) ε aV0 C_d C_d' Ccf B₆ B₆' δ₂ βb)
    (hCd : 0 < C_d * ε) (hU₀ : ∀ p : BPt T, RetainedGaugedBound.AxialOnBlock T p U₀)
    (UW : ({c // c ∈ cO T n} → GLN) → Config N (SequenceAverages.N0 T))
    (hUW : ∀ W ∈ 𝒲, MinimalField T hG aV0 (dataWith T hn hΩ2 V W) (UW W) ∧ CriticalField T hG (UW W) ∧
      ∀ p : BPt T, RetainedGaugedBound.AxialOnBlock T p (UW W))
    (hGW : ∀ W ∈ 𝒲, ∀ b, dataWith T hn hΩ2 V W b ∈ G.carrier) :
    ∀ᶠ W in nhdsWithin W₀ 𝒲, UW W =
      (moveC U₀ (PairConcrete.aC T • retainedBackgroundSolution d (dataWith T hn hΩ2 V W₀) (devB T hn hΩ2 V W₀ W))).gauge
        (principalAdmissibleTransformation T .mean U₀
          (moveC U₀ (PairConcrete.aC T •
            retainedBackgroundSolution d (dataWith T hn hΩ2 V W₀) (devB T hn hΩ2 V W₀ W)))) := by
  obtain ⟨rl, hrl, hrl4, hlog⟩ := log_mem_lie G hGc
  -- the quotients tend to `1`
  have hq : ∀ b : LBond T, ∀ᶠ W in nhds W₀, ‖((dataWith T hn hΩ2 V W b * (dataWith T hn hΩ2 V W₀ b)⁻¹ : GLN) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ < rl := by
    intro b
    have hc : Continuous fun W : {c // c ∈ cO T n} → GLN =>
        ((dataWith T hn hΩ2 V W b * (dataWith T hn hΩ2 V W₀ b)⁻¹ : GLN) : Matrix (Fin N) (Fin N) ℂ) := by
      by_cases h : ∃ c, cBond T hn hΩ2 c = b
      · simp only [dataWith, dif_pos h]
        exact Units.continuous_val.comp ((continuous_apply _).mul continuous_const)
      · simp only [dataWith, dif_neg h]
        exact continuous_const
    have h1 : ((dataWith T hn hΩ2 V W₀ b * (dataWith T hn hΩ2 V W₀ b)⁻¹ : GLN) : Matrix (Fin N) (Fin N) ℂ) = 1 := by
      simp
    have := hc.continuousAt (x := W₀)
    rw [ContinuousAt, h1] at this
    exact (this.eventually (Metric.ball_mem_nhds _ hrl)).mono fun W hW => by
      simpa [Metric.mem_ball, dist_eq_norm] using hW
  have hqall : ∀ᶠ W in nhds W₀, ∀ b : LBond T, ‖((dataWith T hn hΩ2 V W b * (dataWith T hn hΩ2 V W₀ b)⁻¹ : GLN) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ < rl := Filter.eventually_all.mpr hq
  -- the deviation tends to `0`
  have hB : ∀ᶠ W in nhds W₀, ‖devB T hn hΩ2 V W₀ W‖ < C_d * ε := by
    have h := continuousAt_devB T hn hΩ2 V W₀
    rw [ContinuousAt, devB_self] at h
    exact (h.eventually (Metric.ball_mem_nhds _ hCd)).mono fun W hW => by
      simpa [Metric.mem_ball, dist_eq_norm] using hW
  filter_upwards [nhdsWithin_le_nhds hqall, nhdsWithin_le_nhds hB, self_mem_nhdsWithin] with W hWq hWB hW𝒲
  have hlie : ∀ b, devB T hn hΩ2 V W₀ W b ∈ G.lie := fun b =>
    (hlog _ (G.carrier.mul_mem (hGW W hW𝒲 b) (G.carrier.inv_mem (hGW W₀ hW₀ b))) rl (hWq b).le le_rfl).1
  have hmoved := moved_devB T hn hΩ2 V W₀ W fun b => (hWq b).trans_le (hrl4.trans (by norm_num))
  obtain ⟨hMin, hC, hAx⟩ := hUW W hW𝒲
  rw [← hmoved] at hMin
  exact moved_rep_of_clause hG d _ hAt _ hlie hWB.le hU₀ (UW W) hMin hC hAx

/-- A bond of `𝖻(𝒪)` is a bond of the layer `n` of the old sequence. -/
theorem isLayerBond_oldSeq_of_bO (S : SeqDom) {n : ℕ} (hn : n < S.k) (b : Fin 4 × Level[S,n]) (hb : b ∈ bO S n) :
    IsLayerBond (oldSeq S n) (n, levelPoint S n b.2, b.1) := by
  have hk : n ≤ S.k := hn.le
  have hsub : S.Ω (n + 1) ⊆ S.Ω n := S.Ω_succ n
  refine ⟨hk, levelPoint_mem_lattice S hk b.2, ?_, ?_, ?_⟩
  · change levelPoint S n b.2 ∈ (if n ≤ n then S.Ω n else ∅) ∨
      levelPoint S n b.2 + step S n b.1 ∈ (if n ≤ n then S.Ω n else ∅)
    rw [if_pos le_rfl]
    rcases hb with h | h
    · exact Or.inl (hsub h)
    · right
      change levelPoint S n b.2 + step S n b.1 ∈ S.Ω n
      rw [← levelPoint_step S hk b.2 b.1]
      exact hsub h
  · change levelPoint S n b.2 ∉ (if n + 1 ≤ n then S.Ω (n + 1) else ∅)
    rw [if_neg (by omega)]
    exact Set.notMem_empty _
  · change _ ∉ (if n + 1 ≤ n then S.Ω (n + 1) else ∅)
    rw [if_neg (by omega)]
    exact Set.notMem_empty _

/-- **The values of `V^{(n)}` on `𝖻(𝒪)` are layer data of the old sequence.** -/
theorem averaged_eq_layerData_oldSeq (S : SeqDom) {n : ℕ} (hn : n < S.k) (X : Config N (SequenceAverages.N0 S))
    (b : Fin 4 × Level[S,n]) (hb : b ∈ bO S n) :
    averaged S X n b.1 b.2 =
      layerData (oldSeq S n) X ⟨(n, levelPoint S n b.2, b.1), isLayerBond_oldSeq_of_bO S hn b hb⟩ := by
  change averaged S X n b.1 b.2 = averaged S X n b.1 (crd S n (levelPoint S n b.2))
  rw [levelCoordinates S hn.le b.2]

theorem landauValueNorm_one_nonneg (S : SeqDom) {ι : Type*} (σ : ℝ)
    (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ WalkLocal.landauValueNorm (S := S) (fun _ => 1) σ f := by
  unfold WalkLocal.landauValueNorm
  refine Real.sSup_nonneg fun t ht => ?_
  obtain ⟨i, x, rfl⟩ := ht
  simp only [WalkLocal.landauSiteWeight, one_mul]
  exact mul_nonneg (Real.rpow_nonneg (WalkLocal.vectorBlockSpacing_pos _ x).le _) (norm_nonneg _)

/-- **J7.5(b), continuity of the moved layer data at `0`**: from the clause of the background field at `B = 0`
(`φ`, `w` holomorphic, `φ(0)` of norm `0`) and the holomorphy of the layer data of the old sequence. -/
theorem continuousAt_movedLayer {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) {T : SeqDom} (n : ℕ)
    {U₀ : Config N (SequenceAverages.N0 T)} {α₀ a₄ B_H C₆ : ℝ}
    (d : WalkLocal.RetainedCriticalSolutionData hG U₀ α₀ a₄ B_H C₆) (V₀ : LBond T → GLN)
    {ε aV0 C_d C_d' Ccf B₆ B₆' δ₂ βb : ℝ}
    (hAt : RetainedBackgroundFieldAt d V₀ ε aV0 C_d C_d' Ccf B₆ B₆' δ₂ βb) (hCd : 0 ≤ C_d * ε) {r : ℝ}
    (hr : 0 ≤ r)
    (hAna : ∀ (φ : (LBond T → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 T))
      (w : (LBond T → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 T) → GLN),
      AnalyticAt ℂ φ 0 → (∀ x, AnalyticAt ℂ (fun D => (w D x : Matrix (Fin N) (Fin N) ℂ)) 0) →
      WalkLocal.landauFieldNorm (S := T) U₀ (fun _ => 1) (φ 0) ≤ r →
      ∀ c : LBond (oldSeq T n), AnalyticAt ℂ (fun D =>
        (layerData (oldSeq T n) ((moveC U₀ (PairConcrete.aC T • φ D)).gauge (w D)) c :
          Matrix (Fin N) (Fin N) ℂ)) 0)
    (c : LBond (oldSeq T n)) :
    ContinuousAt (fun D => (layerData (oldSeq T n)
      ((moveC U₀ (PairConcrete.aC T • retainedBackgroundSolution d V₀ D)).gauge
        (principalAdmissibleTransformation T .mean U₀
          (moveC U₀ (PairConcrete.aC T • retainedBackgroundSolution d V₀ D)))) c :
        Matrix (Fin N) (Fin N) ℂ)) 0 := by
  have h0 : ‖(0 : LBond T → Matrix (Fin N) (Fin N) ℂ)‖ ≤ C_d * ε := by rw [norm_zero]; exact hCd
  obtain ⟨hφ, -, -, hnorm, hw, -⟩ := hAt.2.2 0 (fun _ => CoreLean.GaugeGroup.lie_subset_lieC G.zero_mem_lie) h0
  have hn1 := landauValueNorm_one_nonneg T (-3)
    (Ds2 (PairConcrete.aC T) U₀ (D1 (PairConcrete.aC T) U₀ (retainedBackgroundSolution d V₀ 0)))
  have hn2 := landauValueNorm_one_nonneg T (-3)
    (fun i => Lap (PairConcrete.aC T) U₀ (retainedBackgroundSolution d V₀ 0 i))
  have hle : WalkLocal.landauFieldNorm (S := T) U₀ (fun _ => 1) (retainedBackgroundSolution d V₀ 0) ≤ r := by
    rw [norm_zero, mul_zero] at hnorm
    linarith
  exact (hAna _ _ hφ hw hle c).continuousAt

/-- **J7.5(b), continuity of `V^{(n)}_W` on `𝖻(𝒪)`**: the value at a bond of `𝖻(𝒪)` of the averages of the step
minimiser is continuous in `W` within `𝒲` at `W₀`. -/
theorem continuousWithinAt_Vn {G : GaugeGroup N} [NeZero N] (hGc : IsClosed G.mats) (hG : G.LieInput)
    (T : SeqDom) {n : ℕ} (hn : n < T.k) (hΩ2 : T.Ω (n + 2) = ∅) (V : LBond T → GLN)
    (W₀ : {c // c ∈ cO T n} → GLN) (𝒲 : Set ({c // c ∈ cO T n} → GLN)) (hW₀ : W₀ ∈ 𝒲)
    {U₀ : Config N (SequenceAverages.N0 T)} {α₀ a₄ B_H C₆ : ℝ}
    (d : WalkLocal.RetainedCriticalSolutionData hG U₀ α₀ a₄ B_H C₆)
    {ε aV0 C_d C_d' Ccf B₆ B₆' δ₂ βb : ℝ}
    (hAt : RetainedBackgroundFieldAt d (dataWith T hn hΩ2 V W₀) ε aV0 C_d C_d' Ccf B₆ B₆' δ₂ βb)
    (hCd : 0 < C_d * ε) (hU₀ : ∀ p : BPt T, RetainedGaugedBound.AxialOnBlock T p U₀)
    (UW : ({c // c ∈ cO T n} → GLN) → Config N (SequenceAverages.N0 T))
    (hUW : ∀ W ∈ 𝒲, MinimalField T hG aV0 (dataWith T hn hΩ2 V W) (UW W) ∧ CriticalField T hG (UW W) ∧
      ∀ p : BPt T, RetainedGaugedBound.AxialOnBlock T p (UW W))
    (hGW : ∀ W ∈ 𝒲, ∀ b, dataWith T hn hΩ2 V W b ∈ G.carrier) {r : ℝ} (hr : 0 ≤ r)
    (hAna : ∀ (φ : (LBond T → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 T))
      (w : (LBond T → Matrix (Fin N) (Fin N) ℂ) → Site (SequenceAverages.N0 T) → GLN),
      AnalyticAt ℂ φ 0 → (∀ x, AnalyticAt ℂ (fun D => (w D x : Matrix (Fin N) (Fin N) ℂ)) 0) →
      WalkLocal.landauFieldNorm (S := T) U₀ (fun _ => 1) (φ 0) ≤ r →
      ∀ c : LBond (oldSeq T n), AnalyticAt ℂ (fun D =>
        (layerData (oldSeq T n) ((moveC U₀ (PairConcrete.aC T • φ D)).gauge (w D)) c :
          Matrix (Fin N) (Fin N) ℂ)) 0)
    (b : Fin 4 × Level[T,n]) (hb : b ∈ bO T n) :
    ContinuousWithinAt (fun W => (averaged T (UW W) n b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) 𝒲 W₀ := by
  let cb : LBond (oldSeq T n) := ⟨(n, levelPoint T n b.2, b.1), isLayerBond_oldSeq_of_bO T hn b hb⟩
  have hF := continuousAt_movedLayer hG n d (dataWith T hn hΩ2 V W₀) hAt hCd.le hr hAna cb
  rw [← devB_self T hn hΩ2 V W₀] at hF
  have hcomp := (hF.comp (continuousAt_devB T hn hΩ2 V W₀)).continuousWithinAt (s := 𝒲)
  have heq : ∀ᶠ W in nhdsWithin W₀ 𝒲, (averaged T (UW W) n b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) =
      ((fun D => (layerData (oldSeq T n)
        ((moveC U₀ (PairConcrete.aC T • retainedBackgroundSolution d (dataWith T hn hΩ2 V W₀) D)).gauge
          (principalAdmissibleTransformation T .mean U₀
            (moveC U₀ (PairConcrete.aC T • retainedBackgroundSolution d (dataWith T hn hΩ2 V W₀) D)))) cb :
          Matrix (Fin N) (Fin N) ℂ)) ∘ devB T hn hΩ2 V W₀) W := by
    filter_upwards [eventually_moved_rep hGc hG T hn hΩ2 V W₀ 𝒲 hW₀ d hAt hCd hU₀ UW hUW hGW] with W hW
    rw [averaged_eq_layerData_oldSeq T hn (UW W) b hb, hW]
    rfl
  exact hcomp.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hW₀)

/-- The plaquette bounds of a regular field, for all pairs of directions. -/
theorem plaqBoundHS_of_regularField {G : GaugeGroup N} (S : SeqDom) (hG : G.LieInput)
    (U : Config N (SequenceAverages.N0 S)) {α : ℝ} (hα : 0 ≤ α) (hU : RegularField S hG U α) (j : ℕ) (hj : j ≤ S.k) :
    BlockHolonomies.PlaqBoundHS U (S.toDomSeq.Ω j) (α * (SequenceAverages.a0 S / sp S.L S.k j)^2) := by
  intro μ ν x hx
  by_cases hμν : μ = ν
  · subst hμν
    rw [LatticePaths.plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    positivity
  · exact (hU.2 j hj).1 μ ν x hμν hx

/-- Continuity into the units from the continuity of the matrices: the inverse of a matrix is continuous at the
invertible matrices. -/
theorem units_continuousWithinAt {X : Type*} [TopologicalSpace X] {f : X → GLN} {s : Set X} {x : X}
    (h : ContinuousWithinAt (fun y => ((f y : GLN) : Matrix (Fin N) (Fin N) ℂ)) s x) :
    ContinuousWithinAt f s x := by
  rw [Units.isEmbedding_embedProduct.isInducing.continuousWithinAt_iff]
  have hinv : ContinuousWithinAt (fun y => (((f y)⁻¹ : GLN) : Matrix (Fin N) (Fin N) ℂ)) s x := by
    have e : (fun y => (((f y)⁻¹ : GLN) : Matrix (Fin N) (Fin N) ℂ)) =
        fun y => Ring.inverse ((f y : GLN) : Matrix (Fin N) (Fin N) ℂ) := by
      funext y; exact (Ring.inverse_unit (f y)).symm
    rw [e]
    exact (NormedRing.inverse_continuousAt (f x)).comp_continuousWithinAt
      (f := fun y => ((f y : GLN) : Matrix (Fin N) (Fin N) ℂ)) h
  exact h.prodMk (MulOpposite.continuous_op.continuousAt.comp_continuousWithinAt hinv)

/-- **Continuity from an eventual representation**: a function of `W` which near `W₀` within `𝒲` equals `F ∘ B`, with
`F` continuous at `B(W₀)` and `B` continuous at `W₀`, is continuous within `𝒲` at `W₀`. -/
theorem continuousWithinAt_of_eventually_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Z} {F : Y → Z} {B : X → Y} {𝒲 : Set X} {W₀ : X} (hW₀ : W₀ ∈ 𝒲)
    (hF : ContinuousAt F (B W₀)) (hB : ContinuousAt B W₀)
    (heq : ∀ᶠ W in nhdsWithin W₀ 𝒲, f W = F (B W)) : ContinuousWithinAt f 𝒲 W₀ := by
  have hc : ContinuousWithinAt (F ∘ B) 𝒲 W₀ := (hF.comp hB).continuousWithinAt
  exact hc.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hW₀)

/-! ### J7.4d: the objects of a setting read `V^{ref}` on the bonds of the blocks of `𝖼'` only -/

section Locality

variable {n : ℕ} [NeZero n]

theorem unitLog_local {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4} {V V' : Config N n}
    (hVV : ∀ ν z, BondBc y h μ ν z → V ν z = V' ν z) (B : Form1 N n) :
    unitLog V B y μ h = unitLog V' B y μ h := by
  have h1 : avgM V y μ h = avgM V' y μ h := avgM_local hn fun ν z h1 h2 => hVV ν z ⟨h1, h2⟩
  have h2 : avgM (moveC V B) y μ h = avgM (moveC V' B) y μ h :=
    avgM_local hn fun ν z h1' h2' => by
      simp only [moveC, hVV ν z ⟨h1', h2'⟩]
  simp only [unitLog, h1, h2]

theorem Qt_local {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4} {V V' : Config N n}
    (hVV : ∀ ν z, BondBc y h μ ν z → V ν z = V' ν z) : Qt V y μ h = Qt V' y μ h := by
  have e : (fun B : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ => (1 / Complex.I : ℂ) •
      LogM ((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Matrix (Fin N) (Fin N) ℂ)) =
      fun B => (1 / Complex.I : ℂ) •
      LogM ((avgM (moveC V' B) y μ h * (avgM V' y μ h)⁻¹ : GLN) : Matrix (Fin N) (Fin N) ℂ) :=
    funext fun B => unitLog_local hn hVV B
  change Qpl V y μ h = Qpl V' y μ h
  unfold Qpl
  rw [e]

theorem Ct_local {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4} {V V' : Config N n}
    (hVV : ∀ ν z, BondBc y h μ ν z → V ν z = V' ν z) (B : Form1 N n) : Ct V B y μ h = Ct V' B y μ h := by
  simp only [Ct, unitLog_local hn hVV B, Qt_local hn hVV]

theorem Ct2_local {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4} {V V' : Config N n}
    (hVV : ∀ ν z, BondBc y h μ ν z → V ν z = V' ν z) (B : Form1 N n) : Ct2 V B y μ h = Ct2 V' B y μ h := by
  have e : (fun B' => Ct V B' y μ h) = fun B' => Ct V' B' y μ h := funext fun B' => Ct_local hn hVV B'
  simp only [Ct2, secondPart, e]

theorem qc_local {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4} {V V' : Config N n}
    (hVV : ∀ ν z, BondBc y h μ ν z → V ν z = V' ν z) : qc V y μ h = qc V' y μ h := by
  simp only [qc, Qt_local hn hVV]

end Locality

/-! ### J7.4d: the restricted setting -/

section Restrict

variable {G : GaugeGroup N} {r₀ : ℝ} {h m k j : ℕ}

open Classical in
/-- `V^{ref}` on `b' ∪ f'`, and `id` elsewhere. -/
def CoordSetting.restrictVref (σ : CoordSetting G r₀ h m k j) : Config N (nn h m k j) := fun ν z =>
  if (ν, z) ∈ σ.bset then σ.Vref ν z else if (ν, z) ∈ fset σ.cset σ.bset then σ.fixed ν z else 1

theorem CoordSetting.restrictVref_eq (σ : CoordSetting G r₀ h m k j) (ν : Fin 4) (z : FineL h m k j)
    (hz : (ν, z) ∈ σ.bset ∨ (ν, z) ∈ fset σ.cset σ.bset) : σ.restrictVref ν z = σ.Vref ν z := by
  classical
  unfold CoordSetting.restrictVref
  by_cases hb : (ν, z) ∈ σ.bset
  · rw [if_pos hb]
  · rw [if_neg hb, if_pos (hz.resolve_left hb)]
    exact (σ.Vref_fixed (ν, z) (hz.resolve_left hb)).symm

/-- The bonds of the blocks of `𝖼'` lie in `b' ∪ f'`. -/
theorem CoordSetting.bondBc_mem (σ : CoordSetting G r₀ h m k j) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset)
    {ν : Fin 4} {z : FineL h m k j} (hz : BondBc (cm h m k j c) h c.1 ν z) :
    (ν, z) ∈ σ.bset ∨ (ν, z) ∈ fset σ.cset σ.bset := by
  by_cases hb : (ν, z) ∈ σ.bset
  · exact Or.inl hb
  · exact Or.inr ⟨hb, c, hc, hz⟩

/-- **The restricted setting**: the same setting with `V^{ref}` replaced by `restrictVref`. -/
def CoordSetting.restrict (σ : CoordSetting G r₀ h m k j) : CoordSetting G r₀ h m k j where
  cset := σ.cset
  bset := σ.bset
  central_mem := σ.central_mem
  fixed := σ.fixed
  fixed_G := σ.fixed_G
  Vref := σ.restrictVref
  Vref_fixed b hb := by
    rw [σ.restrictVref_eq b.1 b.2 (Or.inr hb)]
    exact σ.Vref_fixed b hb
  u := σ.u
  A := σ.A
  u_G := σ.u_G
  u_cm := σ.u_cm
  A_lieC := σ.A_lieC
  A_small := σ.A_small
  gauge_eq c hc ν z hz := by
    rw [← σ.gauge_eq c hc ν z hz]
    simp only [Config.gauge, σ.restrictVref_eq ν z (σ.bondBc_mem hc hz)]

theorem CoordSetting.restrict_Vref_on (σ : CoordSetting G r₀ h m k j) {c : Fin 4 × CoarseL h m k j}
    (hc : c ∈ σ.cset) : ∀ ν z, BondBc (cm h m k j c) h c.1 ν z → σ.restrict.Vref ν z = σ.Vref ν z :=
  fun ν z hz => σ.restrictVref_eq ν z (σ.bondBc_mem hc hz)

/-- **J7.5(c), the family of restricted settings**: from settings with common sets and fixed field, real and with the
averages `W` on `𝒲`, whose reference fields are continuous on `𝖻'` within `𝒲`, the restricted settings form a
`CoordFamily`. -/
def restrictFamily [NeZero N] (hsize : 4 * h + 2 ≤ nn h m k j) {rM : ℝ}
    (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j)) (fixed : Config N (nn h m k j))
    (𝒲 : Set (↥cset → G.carrier)) (h𝒲 : MeasurableSet 𝒲)
    (σ0 : (↥cset → G.carrier) → CoordSetting G (r0 h rM) h m k j)
    (hc : ∀ w, (σ0 w).cset = cset) (hb : ∀ w, (σ0 w).bset = bset) (hf : ∀ w, (σ0 w).fixed = fixed)
    (hreal : ∀ w ∈ 𝒲, (σ0 w).IsReal)
    (havg : ∀ w ∈ 𝒲, ∀ c : ↥cset, avgM (σ0 w).Vref (cm h m k j c.1) c.1.1 h = (w c : GLN))
    (hcont : ∀ w₀ ∈ 𝒲, ∀ b ∈ bset,
      ContinuousWithinAt (fun w => ((σ0 w).Vref b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) 𝒲 w₀) :
    CoordFamily G rM h m k j where
  cset := cset
  bset := bset
  fixed := fixed
  W := 𝒲
  W_meas := h𝒲
  σ w := (σ0 w).restrict
  cset_eq w := hc w
  bset_eq w := hb w
  fixed_eq w := hf w
  real w hw b hbb := by
    change (σ0 w).restrictVref b.1 b.2 ∈ G.carrier
    rw [CoordSetting.restrictVref_eq (σ0 w) b.1 b.2 hbb]
    exact hreal w hw b hbb
  cont := by
    classical
    intro w₀ hw₀
    refine continuousWithinAt_pi.2 fun ν => continuousWithinAt_pi.2 fun z => ?_
    have e : ∀ w, (σ0 w).restrict.Vref ν z =
        if (ν, z) ∈ bset then (σ0 w).Vref ν z else if (ν, z) ∈ fset cset bset then fixed ν z else 1 := by
      intro w
      change (σ0 w).restrictVref ν z = _
      simp only [CoordSetting.restrictVref, hc w, hb w, hf w]
    simp only [e]
    by_cases h1 : (ν, z) ∈ bset
    · simp only [if_pos h1]
      exact units_continuousWithinAt (hcont w₀ hw₀ (ν, z) h1)
    · simp only [if_neg h1]
      exact continuousWithinAt_const
  avg w hw c := by
    rw [← havg w hw c]
    exact avgM_local hsize fun ν z h1 h2 => (σ0 w).restrict_Vref_on ((hc w).symm ▸ c.2) ν z ⟨h1, h2⟩

end Restrict

end

end RetainedUnit
end CoreLean
