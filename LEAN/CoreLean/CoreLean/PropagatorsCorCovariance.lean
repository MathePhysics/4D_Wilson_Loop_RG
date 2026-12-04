import CoreLean.PropagatorsCorWideAverages
import CoreLean.PropagatorsCorKernelEstimate
import CoreLean.SFDirichletCov
import CoreLean.SFGaugeTransfer

/-! Gauge covariance on the retained wide-field regime. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators SFBounds PairConcrete SmallFieldBlocks
  BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "valid" => fun _ : Matˣ => True

omit [NeZero N] in
private theorem adF0_single {n : ℕ} (u : Site n → Matˣ) (y : Site n) (Z : Mat) :
    Pi.single y (Ad (u y) Z) = AdF0 u (Pi.single y Z) := by
  classical
  funext x
  by_cases hx : x = y
  · subst x
    simp [AdF0]
  · simp [AdF0, Pi.single_eq_of_ne hx, Ad]

set_option maxHeartbeats 3300000 in
-- The two averaging conditions carry the conjugation through the fixed Dirichlet compressions.
/-- The retained wide-field propagators, projections, and defining
scalar and vector operators intertwine the gauge actions. -/
theorem retained_propagators_covariant_of_wide_regular (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL : 3 ≤ L) :
    ∃ a : ℝ, 0 < a ∧ ∀ S : SeqDom, S.L = L →
      21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))},
        WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (A : Form1 N (SequenceAverages.N0 S)),
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → A i x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
        RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U A α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      ∀ (u : Site (SequenceAverages.N0 S) → Matˣ), (∀ x, u x ∈ G.carrier) →
      let D := S.ef ⁻¹' ΩD
      let V := AverageHolo.moveC U (truncD S D A)
      let V' := V.gauge u
      let T₀ := SFCov.AdL0 S u
      let T₁ := SFCov.AdL1 S u
      let T_B := SFCov.AdLB S u
      (∀ f : Form0 N (SequenceAverages.N0 S), Gp S hG valid logM V' 1 D (T₀ f) =
        T₀ (Gp S hG valid logM V 1 D f)) ∧
      (∀ μ : BPt S → Mat, blockInvD S hG valid logM V' 1 D (T_B μ) =
        T_B (blockInvD S hG valid logM V 1 D μ)) ∧
      (∀ f : Form0 N (SequenceAverages.N0 S), PsD S hG valid logM V' 1 D (T₀ f) =
        T₀ (PsD S hG valid logM V 1 D f)) ∧
      (∀ f : Form0 N (SequenceAverages.N0 S), RsD S hG valid logM V' 1 D (T₀ f) =
        T₀ (RsD S hG valid logM V 1 D f)) ∧
      (∀ J : Form1 N (SequenceAverages.N0 S), GsD S hG valid logM V' 1 D (aC_ne S) (T₁ J) =
        T₁ (GsD S hG valid logM V 1 D (aC_ne S) J)) ∧
      DeltaP S valid logM V' 1 * T₀ = T₀ * DeltaP S valid logM V 1 ∧
      DeltaAD S hG valid logM V' 1 D (aC_ne S) * T₁ =
        T₁ * DeltaAD S hG valid logM V 1 D (aC_ne S) := by
  obtain ⟨aₛ, haₛ, hScalar⟩ := Wf_analyticAt_and_good_of_wide_regular G hGc hconn L hL
  obtain ⟨aᵥ, haᵥ, hVector⟩ := Qseq_analyticAt_and_good_of_wide_regular G hGc L hL
  refine ⟨min aₛ aᵥ, lt_min haₛ haᵥ, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA hSmall u hu D V V' T₀ T₁ T_B
  have huC (x : Site (SequenceAverages.N0 S)) : u x ∈ G.complexified :=
    AverageHolo.carrier_le_complexified G hGc hconn (hu x)
  have huNorm (x : Site (SequenceAverages.N0 S)) (Z : Mat) : ‖Ad (u x) Z‖ ≤ 2 * ‖Z‖ := by
    rw [SupportCont.opNorm_Ad_unitary (G.unitary _ (hu x))]
    linarith [norm_nonneg Z]
  have hScalarGood := (hScalar S hSL hR hn hWide U α₀ hα₀ hU hReg A hAc α₁ hα₁ hA
    (hSmall.trans (min_le_left _ _))).2
  have hY (b : BPt S) : SFCov.QGood (hS S) S.mT S.k V b.1.1 (crd S b.1.1 b.1.2) := by
    obtain ⟨hb, hTo⟩ := ptOfBP_spec S b
    rw [← hTo]
    exact (hScalarGood (ptOfBP S b) hb).1
  have hg := (hVector S hSL hR hn hWide U α₀ hα₀ hU hReg A α₁ hα₁ hA
    (hSmall.trans (min_le_right _ _))).1
  exact ⟨SFCov.Gp_gauge_loc S hG V u huC huNorm hY 1 D,
    blockInvD_gauge_loc S hG V u huC huNorm hY 1 D,
    PsD_gauge_loc S hG V u huC huNorm hY 1 D,
    RsD_gauge_loc S hG V u huC huNorm hY 1 D,
    GsD_gauge_loc S hG V u huC huNorm hn hg hY 1 D (aC_ne S),
    SFCov.DeltaP_gauge_loc S V u huNorm hY 1,
    DeltaAD_gauge_loc S hG V u huC huNorm hn hg hY 1 D (aC_ne S)⟩

set_option maxHeartbeats 1700000 in
-- Carry the covariance from the block index type to the physically normalised site kernel.
/-- Covariance of the block inverse gives conjugation of its physical
kernel at the two determining sites. -/
theorem projectionMiddleKernel_covariant_of_block_inverse {S : SeqDom} {G : GaugeGroup N}
    (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S)))
    (u : Site (SequenceAverages.N0 S) → Matˣ)
    (hBlock : ∀ μ : BPt S → Mat,
      blockInvD S hG valid logM (V.gauge u) 1 D (SFCov.AdLB S u μ) =
        SFCov.AdLB S u (blockInvD S hG valid logM V 1 D μ))
    (p q : Bp S) (Z : Mat) :
    projectionMiddleKernel hG (V.gauge u) D p q (Ad (u q.1) Z) =
      Ad (u p.1) (projectionMiddleKernel hG V D p q Z) := by
  classical
  have hUB (b : BPt S) : SFCov.uB S u b = u (ptOfBP S b) := by
    obtain ⟨hb, hTo⟩ := ptOfBP_spec S b
    obtain ⟨hLat, hk, -⟩ := detB_facts S hb
    calc
      SFCov.uB S u b = SFCov.uB S u (toBP S (ptOfBP S b) hb) := by rw [hTo]
      _ = _ := congrArg u (ups_crd_ef S hk hLat)
  have hRp (f : Form0 N (SequenceAverages.N0 S)) :
      RpL S (AdF0 u f) = SFCov.AdLB S u (RpL S f) := by
    funext b
    change Ad (u (ptOfBP S b)) (f (ptOfBP S b)) =
      Ad (SFCov.uB S u b) (f (ptOfBP S b))
    rw [hUB]
  have hp : p.1 ∈ detB S.toDomSeq := p.2
  have hExt (μ : BPt S → Mat) :
      extBL S (SFCov.AdLB S u μ) p.1 = Ad (u p.1) (extBL S μ p.1) := by
    change extB S (SFCov.AdLB S u μ) p.1 = Ad (u p.1) (extB S μ p.1)
    simp only [extB, dite_eq_left hp, SFCov.AdLB_apply, hUB, ptOfBP_toBP]
  have hSite (f : Form0 N (SequenceAverages.N0 S)) :
      blockSiteInverse hG S D (V.gauge u) (AdF0 u f) p.1 =
        Ad (u p.1) (blockSiteInverse hG S D V f p.1) := by
    simp only [blockSiteInverse, blockOnSites, LinearMap.comp_apply, hRp, hBlock, hExt]
  rw [projectionMiddleKernel_apply, projectionMiddleKernel_apply, Ad_smul, adF0_single, hSite]

/-- The norm of a physical block entry is preserved when both its field
and its input transform by a unitary gauge. -/
theorem projectionMiddleKernel_norm_covariant_of_block_inverse {S : SeqDom} {G : GaugeGroup N}
    (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S)))
    (u : Site (SequenceAverages.N0 S) → Matˣ) (hu : ∀ x, u x ∈ G.carrier)
    (hBlock : ∀ μ : BPt S → Mat,
      blockInvD S hG valid logM (V.gauge u) 1 D (SFCov.AdLB S u μ) =
        SFCov.AdLB S u (blockInvD S hG valid logM V 1 D μ))
    (p q : Bp S) (Z : Mat) :
    ‖projectionMiddleKernel hG (V.gauge u) D p q (Ad (u q.1) Z)‖ =
      ‖projectionMiddleKernel hG V D p q Z‖ := by
  rw [projectionMiddleKernel_covariant_of_block_inverse hG V D u hBlock,
    SupportCont.opNorm_Ad_unitary (G.unitary _ (hu p.1))]

/-- The same operator-norm bound holds on the complexified Lie algebra
for the original and gauge-transformed block kernels. -/
theorem projectionMiddleKernel_bound_gauge_iff {S : SeqDom} {G : GaugeGroup N}
    (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S)))
    (u : Site (SequenceAverages.N0 S) → Matˣ) (hu : ∀ x, u x ∈ G.carrier)
    (hBlock : ∀ μ : BPt S → Mat,
      blockInvD S hG valid logM (V.gauge u) 1 D (SFCov.AdLB S u μ) =
        SFCov.AdLB S u (blockInvD S hG valid logM V 1 D μ))
    (p q : Bp S) (C : ℝ) :
    (∀ Z ∈ G.lieC, ‖projectionMiddleKernel hG (V.gauge u) D p q Z‖ ≤ C * ‖Z‖) ↔
      (∀ Z ∈ G.lieC, ‖projectionMiddleKernel hG V D p q Z‖ ≤ C * ‖Z‖) := by
  have hEntry := projectionMiddleKernel_norm_covariant_of_block_inverse hG V D u hu hBlock p q
  constructor
  · intro h Z hZ
    have hb := h (Ad (u q.1) Z) (RelativeAverage.Ad_mem_lieC_of_mem G (hu q.1) hZ)
    rwa [hEntry, SupportCont.opNorm_Ad_unitary (G.unitary _ (hu q.1))] at hb
  · intro h Z hZ
    let X := Ad (u q.1)⁻¹ Z
    have hX := RelativeAverage.Ad_mem_lieC_of_mem G (G.carrier.inv_mem (hu q.1)) hZ
    have hZX : Ad (u q.1) X = Z := by
      change Ad (u q.1) (Ad (u q.1)⁻¹ Z) = Z
      rw [← Ad_mul, mul_inv_cancel, Ad_one]
    have hNorm : ‖X‖ = ‖Z‖ :=
      SupportCont.opNorm_Ad_unitary (G.unitary _ (G.carrier.inv_mem (hu q.1))) Z
    have hGauge := hEntry X
    rw [hZX] at hGauge
    rw [hGauge, ← hNorm]
    exact h X hX

set_option maxHeartbeats 1600000 in
-- A signed difference intertwines the same gauge action as the projection.
/-- The physical projection kernel with either signed difference at
either endpoint transforms by the adjoint actions at those endpoints. -/
theorem projectionKernel_covariant_of_projection {S : SeqDom} {G : GaugeGroup N}
    (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S)) (D : Set (Site (SequenceAverages.N0 S)))
    (u : Site (SequenceAverages.N0 S) → Matˣ)
    (hP : ∀ f : Form0 N (SequenceAverages.N0 S),
      PsD S hG valid logM (V.gauge u) 1 D (AdF0 u f) = AdF0 u (PsD S hG valid logM V 1 D f))
    (s t : Option (Bool × Fin 4)) (x y : Site (SequenceAverages.N0 S)) (Z : Mat) :
    projectionKernel hG (V.gauge u) D (projectionDifference S (V.gauge u) s)
        (projectionDifference S (V.gauge u) t) x y (Ad (u y) Z) =
      Ad (u x) (projectionKernel hG V D (projectionDifference S V s) (projectionDifference S V t) x y Z) := by
  have hDiff (b : Option (Bool × Fin 4)) (f : Form0 N (SequenceAverages.N0 S)) :
      projectionDifference S (V.gauge u) b (AdF0 u f) =
        AdF0 u (projectionDifference S V b f) := by
    cases b with
    | none => rfl
    | some b =>
      obtain ⟨sign, i⟩ := b
      cases sign <;> simp only [projectionDifference, physicalScalarDifference_apply, Bool.false_eq_true,
        ite_false, ite_true, Dfw_gauge, Dbw_gauge]
  let L  := projectionDifference S V s
  let R  := projectionDifference S V t
  let L' := projectionDifference S (V.gauge u) s
  let R' := projectionDifference S (V.gauge u) t
  let c := ((SequenceAverages.a0 S ^ (-4 : ℤ) : ℝ) : ℂ)
  change c • L' (PsD S hG valid logM (V.gauge u) 1 D (R' (Pi.single y (Ad (u y) Z)))) x =
    Ad (u x) (c • L (PsD S hG valid logM V 1 D (R (Pi.single y Z))) x)
  rw [adF0_single, hDiff t, hP, hDiff s, Ad_smul]
  rfl

omit [NeZero N] in
/-- The lifted cube logarithms stay the same when the background is
gauged and the local gauge is composed with the inverse change. -/
theorem regWide_gauge_of_mem {n : ℕ} [NeZero n] {S : Blocks.DomSeq n} {G : GaugeGroup N}
    {m : ℕ} {U : Config N n} {α : ℝ} {R : Set (Site n)} {two : Bool}
    (hReg : S.RegWide G m U α R two) (u : Site n → Matˣ) (hu : ∀ x, u x ∈ G.carrier) :
    S.RegWide G m (U.gauge u) α R two := by
  intro j hj c size hc hR
  obtain ⟨g, A, hg, hLinks, hDiff, hSecond⟩ := hReg j hj c size hc hR
  let v (x : Blocks.Zp) := g x * (u (Blocks.proj x))⁻¹
  refine ⟨v, A, fun x hx => G.carrier.mul_mem (hg x hx) (G.carrier.inv_mem (hu _)),
    ?_, hDiff, hSecond⟩
  intro i x hx hx'
  obtain ⟨hLie, hLink, hBound⟩ := hLinks i x hx hx'
  refine ⟨hLie, ?_, hBound⟩
  rw [← hLink]
  simp only [v, Config.gauge, Blocks.DomSeq.proj_add_ez]
  group

omit [NeZero N] in
/-- A unitary gauge preserves the wide-field perturbation strength,
including the covariant first differences at the retained boundary. -/
theorem regCovFieldOn_gauge_of_mem {S : SeqDom} {G : GaugeGroup N}
    {D : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)}
    {A : Form1 N (SequenceAverages.N0 S)} {α : ℝ} (hA : RegCovFieldOn S D U A α)
    (u : Site (SequenceAverages.N0 S) → Matˣ) (hu : ∀ x, u x ∈ G.carrier) :
    RegCovFieldOn S D (U.gauge u) (AdF1 u A) α := by
  constructor
  · intro j i x hx hj hj'
    simp only [AdF1, SupportCont.opNorm_Ad_unitary (G.unitary _ (hu x))]
    exact hA.value j i x hx hj hj'
  · intro j i k x hx hx' h₀ h₁ h₂ h₃
    simp only [Config.gauge, AdF1, Ad_gauge, ← Ad_sub,
      SupportCont.opNorm_Ad_unitary (G.unitary _ (hu x))]
    exact hA.difference j i k x hx hx' h₀ h₁ h₂ h₃

omit [NeZero N] in
/-- Zero extension of the relative field commutes with a gauge change. -/
theorem truncated_moveC_gauge (S : SeqDom) (D : Set (Site (SequenceAverages.N0 S)))
    (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → Matˣ) :
    (AverageHolo.moveC U (truncD S D A)).gauge u =
      AverageHolo.moveC (U.gauge u) (truncD S D (AdF1 u A)) := by
  rw [← RelativeAverage.moveC_gauge]
  congr 1
  funext i x
  change Ad (u x) (truncD S D A i x) = truncD S D (AdF1 u A) i x
  by_cases hx : x ∈ nearD S D
  · rw [truncD_of_mem hx, truncD_of_mem hx]
    rfl
  · rw [truncD_of_not_mem hx, truncD_of_not_mem hx]
    simp [Ad]

omit [NeZero N] in
/-- Point values, supremum norms, weighted Hilbert–Schmidt sums, and
transported Hölder norms are preserved by a real gauge change. -/
theorem retained_field_norms_gauge_of_mem {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]
    (G : GaugeGroup N) (u : Site n → Matˣ) (hu : ∀ x, u x ∈ G.carrier)
    (f : ι → Site n → Mat) :
    let f' := fun i x => Ad (u x) (f i x)
    (∀ i x, ‖f' i x‖ = ‖f i x‖) ∧ ‖f'‖ = ‖f‖ ∧
    (∀ w : ι → Site n → ℝ, (∑ x, ∑ i, w i x * hs2 (f' i x)) = ∑ x, ∑ i, w i x * hs2 (f i x)) ∧
    ∀ (L j : ℕ) (U : Config N n) (β : ℝ),
      Transports.holderNorm L j (U.gauge u) β f' = Transports.holderNorm L j U β f := by
  intro f'
  have hUnit (x : Site n) := G.unitary _ (hu x)
  have hNorm (i : ι) (x : Site n) : ‖f' i x‖ = ‖f i x‖ :=
    SupportCont.opNorm_Ad_unitary (hUnit x) _
  have hSup : ‖f'‖ = ‖f‖ := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun i =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg f)).2 fun x => ?_
      rw [hNorm]
      exact (norm_le_pi_norm (f i) x).trans (norm_le_pi_norm f i)
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg f')).2 fun i =>
        (pi_norm_le_iff_of_nonneg (norm_nonneg f')).2 fun x => ?_
      rw [← hNorm]
      exact (norm_le_pi_norm (f' i) x).trans (norm_le_pi_norm f' i)
  refine ⟨hNorm, hSup, fun w => ?_, fun L j U β => holderNorm_gauge_unitary L j U u hUnit β f⟩
  exact Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun i _ => congrArg (w i x * ·) (hs2_Ad_unitary (hUnit x) _)

end CoreLean.WalkLocal
