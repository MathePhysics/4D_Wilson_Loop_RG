module

public import CoreLean.RetainedAdmissibleCauchy

@[expose] public section

/-! Compatibility of the logarithm chart with the averaged transformation
near the zero gauge parameter. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
open RelativeAverage LatticePaths BlockPaths PairConcrete Metric Filter Set NormedSpace WalkLocal
open AxialStraightLattice BoxGeometry RegularAverages LevelsBridge SFBounds
open scoped Matrix.Norms.L2Operator Topology

noncomputable section
variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars[" S "]" => Form0 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

/-- The size of the path exponents of the base transports in the
determining blocks. The factor of two allows the conjugation in the chart. -/
def SmallBaseTransports (S : SeqDom) (U₀ : Cfg[S]) : Prop :=
  ∀ (p : BPt S) j, j < p.val.1 → ∀ y : Level[S,j + 1],
    levelPoint S (j + 1) y ∈ S.Δy p.val →
    ∀ x i, ‖expsG (averaged S U₀ j) (embedSite[S] j y) (hS S) x i‖ ≤ 1 / 2048

lemma cell_self (S : SeqDom) (j : ℕ) (x : Tor (ellT S.L S.mT)) :
    x ∈ Δ S.L S.k S.mT j x := by
  rw [Δ, mem_cell, sub_self, norm_zero]
  exact div_nonneg (Lattices.sp_pos S.Lpos _).le (by norm_num)

private lemma cell_subset_of_mem (S : SeqDom) {j J : ℕ} (hj : j ≤ J) (hJ : J ≤ S.k)
    {x y : Tor (ellT S.L S.mT)} (hx : x ∈ S.TL j) (hy : y ∈ S.TL J)
    (hxy : x ∈ Δ S.L S.k S.mT J y) :
    Δ S.L S.k S.mT j x ⊆ Δ S.L S.k S.mT J y := by
  induction J generalizing y with
  | zero =>
    have h : j = 0 := by omega
    subst j
    obtain ⟨z, _, hUnique⟩ := S.unique_cell hJ hx
    have hX := hUnique x ⟨hx, cell_self S 0 x⟩
    have hY := hUnique y ⟨hy, hxy⟩
    rw [hX.trans hY.symm]
  | succ J ih =>
    by_cases h : j = J + 1
    · subst j
      obtain ⟨z, _, hUnique⟩ := S.unique_cell hJ (SFBounds.T_zero_of_mem S hx)
      have hX := hUnique x ⟨hx, cell_self S (J + 1) x⟩
      have hY := hUnique y ⟨hy, hxy⟩
      rw [hX.trans hY.symm]
    · rw [Δ_eq_iUnion S.L_odd (by omega) hJ hy, Nat.add_sub_cancel] at hxy
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 hxy
      have hzT : z ∈ S.TL J := by
        simpa [Bn] using hz.2
      exact (ih (by omega) (by omega) hzT hxz).trans
        (S.Δ_subset_succ (y := z) (w := y) hJ hzT hy hz.1)

private lemma adjoint_le_of_normProduct (g : GLN) {C : ℝ}
    (hg : ‖(g : Mat)‖ * ‖((g⁻¹ : GLN) : Mat)‖ ≤ C) (X : Mat) : ‖Ad g X‖ ≤ C * ‖X‖ := by
  calc
    _ ≤ ‖(g : Mat)‖ * ‖X‖ * ‖((g⁻¹ : GLN) : Mat)‖ := GroupMean.norm_Ad_le _ _
    _ = (‖(g : Mat)‖ * ‖((g⁻¹ : GLN) : Mat)‖) * ‖X‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)

private lemma adjoint_inv_le_of_normProduct (g : GLN) {C : ℝ}
    (hg : ‖(g : Mat)‖ * ‖((g⁻¹ : GLN) : Mat)‖ ≤ C) (X : Mat) :
    ‖Ad g⁻¹ X‖ ≤ C * ‖X‖ :=
  adjoint_le_of_normProduct g⁻¹ (by simpa only [inv_inv, mul_comm] using hg) X

private lemma normProduct_eventually_small {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : E → GLN} (hg : g 0 = 1) (h : DifferentiableAt ℂ (fun z => (g z : Mat)) 0) :
    ∀ᶠ z in 𝓝 0, ‖(g z : Mat)‖ * ‖(((g z)⁻¹ : GLN) : Mat)‖ ≤ 5 / 4 := by
  have hInv := RelativeAverage.inv_one h.hasFDerivAt hg
  have hc := h.continuousAt.norm.mul hInv.continuousAt.norm
  have h0 : ‖(g 0 : Mat)‖ * ‖(((g 0)⁻¹ : GLN) : Mat)‖ < 5 / 4 := by
    rw [hg, _root_.inv_one, Units.val_one, norm_one, one_mul]
    norm_num
  exact (hc.eventually_lt continuousAt_const h0).mono fun _ h => h.le

private lemma pureGauge_normalized (S : SeqDom) (U₀ : Cfg[S]) (u : Fine[S] → GLN)
    (j : ℕ) (hj : j ≤ S.k) :
    let W := U₀.gauge (fun x => (u x)⁻¹)
    let F := admissibleFactorData S .mean U₀ W j
    F.1 = (averaged S U₀ j).gauge (fun z => (F.2 z)⁻¹ * (u (liftSite[S] j z))⁻¹) := by
  intro W F
  let q := fun x => (u x)⁻¹
  have hW : averaged S W j = (averaged S U₀ j).gauge (q ∘ liftSite[S] j) :=
    SFCov.Mpow_gauge _ _ _ U₀ q j hj
  have hF : averaged S W j = F.1.gauge F.2 := averaged_eq_gauge_factorData S .mean U₀ W j hj
  rw [← gauge_gauge_inv F.1 F.2, ← hF, hW]
  funext μ x
  simp only [Config.gauge, Function.comp_apply, q]
  group
private theorem pureGauge_factors_on_cell (S : SeqDom) (U₀ : Cfg[S]) (u : Fine[S] → GLN)
    (hBase : SmallBaseTransports S U₀)
    (hN : ∀ j ≤ S.k, ∀ z : Level[S,j],
      ‖(averagedGauge S .mean U₀ u j z : Mat)‖ *
        ‖((averagedGauge S .mean U₀ u j z)⁻¹ : GLN).val‖ ≤ 5 / 4)
    (p : BPt S) (j : ℕ) (hj : j ≤ p.val.1) (y : Level[S,j])
    (hCell : Δ S.L S.k S.mT j (levelPoint S j y) ⊆ Δ S.L S.k S.mT p.val.1 p.val.2) :
    (admissibleFactorData S .mean U₀ (U₀.gauge (fun x => (u x)⁻¹)) j).2 y =
      (u (liftSite[S] j y))⁻¹ * averagedGauge S .mean U₀ u j y := by
  let W := U₀.gauge (fun x => (u x)⁻¹)
  let F := admissibleFactorData S .mean U₀ W
  let V := averagedGauge S .mean U₀ u
  let U := fun j z => u (liftSite[S] j z)
  change (F j).2 y = (U j y)⁻¹ * V j y
  induction j with
  | zero => simp [F, W, U, V, admissibleFactorData, SFCov.ups, averagedGauge]
  | succ j ih =>
    have hjp : j < p.val.1 := Nat.lt_of_succ_le hj
    have hjk : j < S.k := hjp.trans_le p.property.1
    let z := embedSite[S] j y
    let w (x : Pts (hS S)) := ofs z (offP (hS S) x)
    let g (x : Level[S,j]) := ((F j).2 x)⁻¹ * (U j x)⁻¹
    have hHere : levelPoint S (j + 1) y ∈ S.Δy p.val := S.mem_Δy.mpr
      ⟨hCell (cell_self S _ _), SFBounds.T_zero_of_mem S (levelPoint_mem_lattice S hjk.succ_le _)⟩
    have hLower (x : Level[S,j]) (hx : Δ S.L S.k S.mT j (levelPoint S j x) ⊆
        Δ S.L S.k S.mT (j + 1) (levelPoint S (j + 1) y)) :
        (F j).2 x = (U j x)⁻¹ * V j x := ih hjp.le x (hx.trans hCell)
    have hCentre : (F j).2 z = (U j z)⁻¹ * V j z := by
      apply hLower
      have hd : AxialReference.InM (hS S) (0 : Fin 4 → ℤ) := fun ν => by simp
      simpa only [ofs_zero] using child_cell_subset S hjk y 0 hd
    have hgCentre : g z = (V j z)⁻¹ := by
      dsimp only [g]
      rw [hCentre]
      group
    have hgChild (x : Pts (hS S)) : g (w x) = (V j (w x))⁻¹ := by
      have hw := hLower (w x) (child_cell_subset S hjk y (offP (hS S) x) (offP_inM (hS S) x))
      dsimp only [g]
      rw [hw]
      group
    have hCov : BlockTransportGaugeDomain .mean (averaged S U₀ j) g z (hS S) := by
      refine ⟨fun X => ?_, fun x i => (hBase p j hjp y hHere x i).trans (by norm_num)⟩
      rw [hgCentre]
      exact (adjoint_inv_le_of_normProduct (V j z) (hN j hjk.le z) X).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
    have hT (x : Pts (hS S)) :
        blockTransport .mean (F j).1 z (hS S) x =
          (V j z)⁻¹ * blockTransport .mean (averaged S U₀ j) z (hS S) x * V j (w x) := by
      have he : (F j).1 = (averaged S U₀ j).gauge g := pureGauge_normalized S U₀ u j hjk.le
      rw [he, blockTransport_gauge _ _ _ _ _ _ hCov, hgCentre]
      change _ * _ * (g (w x))⁻¹ = _
      rw [hgChild x, inv_inv]
    have hStep : admissibleStepFactor S .mean U₀ j (F j).1 y = expMeanLog S (fun x =>
        let T := blockTransport .mean (averaged S U₀ j) z (hS S) x
        (V j z)⁻¹ * T * V j (w x) * T⁻¹) := by
      unfold admissibleStepFactor
      change expMeanLog S (fun x => blockTransport .mean (F j).1 z (hS S) x *
        (blockTransport .mean (averaged S U₀ j) z (hS S) x)⁻¹) = _
      congr 1
      funext x
      rw [hT]
    change (F j).2 z * admissibleStepFactor S .mean U₀ j (F j).1 y =
      (U j z)⁻¹ * (V j z * expMeanLog S (fun x =>
        let T := blockTransport .mean (averaged S U₀ j) z (hS S) x
        (V j z)⁻¹ * T * V j (w x) * T⁻¹))
    rw [hStep, hCentre, mul_assoc]

private theorem pureGauge_transportDomain (S : SeqDom) (U₀ : Cfg[S]) (u : Fine[S] → GLN)
    (hBase : SmallBaseTransports S U₀)
    (hU : ∀ x, ‖(u x : Mat)‖ * ‖((u x)⁻¹ : GLN).val‖ ≤ 5 / 4)
    (hN : ∀ j ≤ S.k, ∀ z : Level[S,j],
      ‖(averagedGauge S .mean U₀ u j z : Mat)‖ *
        ‖((averagedGauge S .mean U₀ u j z)⁻¹ : GLN).val‖ ≤ 5 / 4)
    (p : BPt S) :
    AdmissibilityBlockDomain S U₀ (U₀.gauge (fun x => (u x)⁻¹)) u p := by
  intro j hj y hy
  have hjk := hj.trans_le p.property.1
  let W := U₀.gauge (fun x => (u x)⁻¹)
  let F := admissibleFactorData S .mean U₀ W j
  let V := averagedGauge S .mean U₀ u j
  let z := embedSite[S] j y
  let g (x : Level[S,j]) := (F.2 x)⁻¹ * (u (liftSite[S] j x))⁻¹
  let q := fun x => (u (liftSite[S] j x))⁻¹
  have hY : Δ S.L S.k S.mT (j + 1) (levelPoint S (j + 1) y) ⊆ Δ S.L S.k S.mT p.val.1 p.val.2 :=
    cell_subset_of_mem S hj.succ_le p.property.1 (levelPoint_mem_lattice S hjk.succ_le y)
      p.property.2.1.2 (S.mem_Δy.mp hy).1
  have hZ : Δ S.L S.k S.mT j (levelPoint S j z) ⊆ Δ S.L S.k S.mT p.val.1 p.val.2 := by
    have hd : AxialReference.InM (hS S) (0 : Fin 4 → ℤ) := fun ν => by simp
    simpa only [ofs_zero] using (child_cell_subset S hjk y 0 hd).trans hY
  have hFactor : F.2 z = (u (liftSite[S] j z))⁻¹ * V z :=
    pureGauge_factors_on_cell S U₀ u hBase hN p j hj.le z hZ
  have hg : g z = (V z)⁻¹ := by
    dsimp only [g]
    rw [hFactor]
    group
  have hRaw : averaged S W j = (averaged S U₀ j).gauge q :=
    SFCov.Mpow_gauge _ _ _ U₀ (fun x => (u x)⁻¹) j hjk.le
  have hNorm : F.1 = (averaged S U₀ j).gauge g := pureGauge_normalized S U₀ u j hjk.le
  have hExp (x i) : ‖expsG (averaged S U₀ j) z (hS S) x i‖ ≤ 1 / 2048 :=
    hBase p j hj y hy x i
  have hUadj := adjoint_le_of_normProduct _ (hU (liftSite[S] j z))
  have hUinv := adjoint_inv_le_of_normProduct _ (hU (liftSite[S] j z))
  have hVadj := adjoint_le_of_normProduct _ (hN j hjk.le z)
  have hVinv := adjoint_inv_le_of_normProduct _ (hN j hjk.le z)
  change BlockTransportGaugeDomain .mean (averaged S W j) (u ∘ liftSite[S] j) z (hS S) ∧
    BlockTransportGaugeDomain .mean F.1 F.2 z (hS S)
  refine ⟨⟨fun X => ?_, fun x i => ?_⟩, ⟨fun X => ?_, fun x i => ?_⟩⟩
  · exact (hUadj X).trans (by linarith [norm_nonneg X])
  · rw [hRaw, expsG_gauge]
    change ‖Ad ((u (liftSite[S] j z))⁻¹) (expsG (averaged S U₀ j) z (hS S) x i)‖ ≤ _
    exact (hUinv _).trans (by linarith [hExp x i])
  · rw [hFactor, Ad_mul]
    exact (hUinv _).trans (by linarith [hVadj X, norm_nonneg X])
  · rw [hNorm, expsG_gauge]
    change ‖Ad (g z) (expsG (averaged S U₀ j) z (hS S) x i)‖ ≤ _
    rw [hg]
    exact (hVinv _).trans (by linarith [hExp x i])

/-- Small base transports give the chart neighbourhood at the zero
correction for the actual averaged transformation. -/
theorem admissibilityChartAtZero_of_smallBaseTransports (S : SeqDom) (U₀ : Cfg[S])
    (hBase : SmallBaseTransports S U₀) : AdmissibilityChartAtZero S U₀ := by
  let u (lam : Scalars[S]) (x : Fine[S]) := expU (Complex.I • lam x)
  have hU : ∀ᶠ lam in 𝓝 (0 : Scalars[S]), ∀ x,
      ‖(u lam x : Mat)‖ * ‖(((u lam x)⁻¹ : GLN) : Mat)‖ ≤ 5 / 4 := by
    apply eventually_all.2
    intro x
    have hZ : u 0 x = 1 := by simp [u]
    let P : Scalars[S] →L[ℂ] Mat := Complex.I • ContinuousLinearMap.proj x
    have hD : DifferentiableAt ℂ (fun lam => (u lam x : Mat)) 0 :=
      ((exp_analytic _).comp_of_eq (P.analyticAt 0) rfl).differentiableAt
    exact normProduct_eventually_small hZ hD
  have hN : ∀ᶠ lam in 𝓝 (0 : Scalars[S]), ∀ j : Fin (S.k + 1), ∀ z : Level[S,j],
      ‖(averagedGauge S .mean U₀ (u lam) j z : Mat)‖ *
        ‖(((averagedGauge S .mean U₀ (u lam) j z)⁻¹ : GLN) : Mat)‖ ≤ 5 / 4 := by
    apply eventually_all.2
    intro j
    apply eventually_all.2
    intro z
    exact normProduct_eventually_small (averagedGauge_exp_zero S U₀ j z)
      (hasFDerivAt_coe_averagedGauge S U₀ j z).differentiableAt
  let r : ℝ := (2 : ℝ)⁻¹ ^ 14
  have hr : 0 < r := by dsimp [r]; positivity
  have hBound : ∀ᶠ lam in 𝓝 (0 : Scalars[S]), GaugeCorrectionBound S U₀ lam r := by
    let P := (correctionDiamondMap (N := N) S U₀).toContinuousLinearMap
    have hc : ContinuousAt (fun lam => ‖P lam‖) 0 := P.continuous.continuousAt.norm
    filter_upwards [hc.eventually_lt continuousAt_const (by simpa using hr)] with lam hlam
    exact (correctionDiamondMap_norm_le_iff S U₀ lam hr.le).1 hlam.le
  have hz : ∀ μ x, vectorBlockSpacing S x * ‖(0 : Forms[S]) μ x‖ ≤ 0 := by simp
  filter_upwards [hU, hN, hBound] with lam hlu hln hb
  have he := correctedField_move_eq_gauge S U₀ 0 lam
    (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 14) (le_refl r) hz hb
  rw [smul_zero, RelativeAverage.moveC_zero] at he
  refine ⟨he, ?_⟩
  rw [← he]
  exact pureGauge_transportDomain S U₀ (u lam) hBase hlu (fun j hj => hln ⟨j, by omega⟩)

private theorem small_expsG_of_box {n : ℕ} [NeZero n] (V : Config N n)
    (hV : V.IsGaugeField) (z : Site n) (h : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hP : PlaqBound V (boxR z (AxialReference.loB h) (fun _ => (h : ℤ))) β)
    (hSmall : 6 * (h : ℝ) ^ 2 * β ≤ 1 / 4096) (x : Pts h) (i : Fin (nG h x)) :
    ‖expsG V z h x i‖ ≤ 1 / 2048 := by
  have h := paths_pair_bound hV hβ hP _ (AxialReference.inM_zero h) (offP_inM h x)
    (AxialReference.natAbs_le (offP_inM h x)) (ordG h x (enumG h x i)) (ordG h x (firstG h x))
    (ordG_perm h x _) (ordG_perm h x _)
  have he := h.trans hSmall
  unfold expsG holG
  rw [norm_smul, norm_div, norm_one, Complex.norm_I, div_one, one_mul]
  exact (norm_LogM_le (he.trans (by norm_num))).trans (by linarith)

/-- The derivative chart only reads plaquettes in the positive
averaging regions of its determining blocks. -/
theorem smallBaseTransports_of_local_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l < S.k, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      LatticeKappa.IsGField G U₀ → ∀ W : Set Fine[S],
        AdmissibilityPlaquettesOn S U₀ W α →
        SmallBaseTransports S U₀ := by
  obtain ⟨δR, hδR, hRef⟩ := vbchain_chart_reference G hGc h hh
  let C := 12 * (h : ℝ) ^ 2 * Real.sqrt N + 1
  let δ := min δR (1 / (4096 * C))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨δ, lt_min hδR (by positivity), ?_⟩
  intro S hEq hSize hRM U₀ α hα hαδ hU W hLocal p j hj y hy x i
  subst h
  let h := hS S
  let n := j + 1
  let t := levelPoint S n y
  let y₀ := crd S 0 t
  have hjk : j < S.k := hj.trans_le p.property.1
  have hn := hjk.succ_le
  have hTL : t ∈ S.TL n := levelPoint_mem_lattice S hn y
  have hFine : S.ef y₀ = t :=
    BlockFormDirichlet.LayerBump.ef_crd0 S (T_zero_of_mem S hTL)
  have hLat : Blocks.InLat S.L n y₀ := by
    apply (inLat_iff S.Lpos (N0_eq S) y₀).2
    change S.ef y₀ ∈ S.TL n
    rwa [hFine]
  have hΩ : y₀ ∈ S.toDomSeq.Ω n := by
    have htΩ : t ∈ S.Ω p.val.1 :=
      S.Δ_subset_Ω p.property.1 p.property.2.1.2 p.property.2.1.1 (S.mem_Δy.mp hy).1
    change S.ef y₀ ∈ S.Ω n
    rw [hFine]
    exact S.Ω_anti hj.succ_le htΩ
  let c := c0Of S hLat
  let base := baseOf h S.mT S.k c n
  let z := embedSite[S] j y
  let V := VBchain h S.mT S.k G U₀
  let α' := (S.L : ℝ) ^ 2 * α
  have hBase₀ : base 0 = y₀ := baseOf_zero S hLat
  have hTopCr : crd S n t = y := by
    have hinj : Function.Injective (levelPoint S n) := by
      apply emb_injective S.Lpos
      simp only [nn, ← L_eq]
    exact hinj (levelPoint_crd S hn hTL)
  have hTop : base n = y := by
    have hn' : n ≤ S.k := hjk.succ_le
    have he : base n = crd S n (S.ef y₀) := (crd_ef S hn' hLat).symm
    rwa [hFine, hTopCr] at he
  have hDown : img h (base j) j 0 = z := by
    rw [img, show qt h j 0 = 0 by funext σ; simp [qt], ofs_zero]
    have ho : up h S.mT S.k j (base (j + 1)) = base j :=
      base_up h S.mT S.k c n j (by exact lt_add_one j) hjk
    rw [hTop] at ho
    exact ho.symm
  have hjΩ (w : Fin 4 → ℤ) (hw : Rg h n 0 0 w) :
      img h (base 0) 0 w ∈ W ∩ (S.ef ⁻¹' S.Ω j) := by
    constructor
    · rw [hBase₀,SFBounds.img_zero]
      exact hLocal.region (Nat.zero_lt_succ j) y₀ hΩ w hw
    · have hreg := region_scale_gen hRM hΩ w hw
      apply S.mem_toDomSeq_Ω.1
      rw [hBase₀, SFBounds.img_zero]
      exact (S.toDomSeq.mem_iff _ _).2 (by change j + 1 ≤ _ at hreg; omega)
  have hStep (w : Fin 4 → ℤ) (μ : Fin 4) :
      img h (base 0) 0 (w + Pi.single μ 1) = img h (base 0) 0 w + unit _ μ := by
    simpa only [pow_zero, one_smul] using (img_unit (base 0) (x := w) (k := 0)
      (by intro σ; simp) μ).symm
  let L : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hL : L = (S.L : ℝ) := by dsimp [L]; exact_mod_cast (L_eq S).symm
  have hL₁ : 1 ≤ L := by rw [hL]; exact_mod_cast (by have := S.three_le_L; omega : 1 ≤ S.L)
  have hPlaq (μ ν w) (_ : Lat (Lz h) 0 w) (hw : Rg h n 0 0 w)
      (hwμ : Rg h n 0 0 (w + Pi.single μ 1)) (hwν : Rg h n 0 0 (w + Pi.single ν 1))
      (hwμν : Rg h n 0 0 (w + Pi.single μ 1 + Pi.single ν 1)) :
      hs ((plaq U₀ μ ν (img h (base 0) 0 w) : Mat) - 1) ≤ α' * ((L ^ 2)⁻¹) ^ n := by
    by_cases he : μ = ν
    · subst ν
      rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      dsimp [α']
      positivity
    · have hp : PlaqIn (W ∩ (S.ef ⁻¹' S.Ω j)) μ ν (img h (base 0) 0 w) := by
        refine ⟨hjΩ _ hw, ?_, ?_, ?_⟩
        · rw [← hStep]; exact hjΩ _ hwμ
        · rw [← hStep]; exact hjΩ _ hwν
        · rw [← hStep, ← hStep]; exact hjΩ _ hwμν
      have hScale : a0 S / sp S.L S.k j = ((S.L : ℝ) ^ j)⁻¹ := by
        change eta S.L S.k / ((S.L : ℝ) ^ j * eta S.L S.k) = _
        field_simp [(a0_pos S).ne']
      have h := hLocal.bound j hjk.le _ _ _ he hp
      rw [hScale] at h
      refine h.trans_eq ?_
      have hPowEq : (((S.L : ℝ) ^ 2)⁻¹) ^ j = (((S.L : ℝ) ^ j)⁻¹) ^ 2 := by
        simp [inv_pow, ← pow_mul, Nat.mul_comm]
      have hPowSucc : (((S.L : ℝ) ^ 2)⁻¹) ^ (j + 1) =
          (((S.L : ℝ) ^ 2)⁻¹) ^ j * (((S.L : ℝ) ^ 2)⁻¹) := pow_succ _ _
      have hLNonzero : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
      rw [hL, show n = j + 1 from rfl, hPowSucc, hPowEq]
      dsimp only [α']
      field_simp [hLNonzero]
  have hα' : 0 ≤ α' := by dsimp [α']; positivity
  obtain ⟨hBase, hRec⟩ := hRef S.mT S.k n hn U₀ hU 0 c α' (fun l hl => hSize l (hl.trans_le hn))
    hα' (hαδ.trans (min_le_left _ _)) hPlaq
  have hR₀ : Rg h n 0 n 0 := by
    have hH : Hw h n n = 0 := by simp [Hw]
    have hPow := pow_nonneg (Lz_pos h).le n
    intro σ
    simp only [Pi.zero_apply, hH, neg_zero, add_zero, or_self]
    split_ifs <;> constructor <;> linarith
  have hR₁ : Rg h n 0 n (0 + Lz h ^ n • Pi.single 0 1) := by
    have hH : Hw h n n = 0 := by simp [Hw]
    have hPow := pow_nonneg (Lz_pos h).le n
    intro σ
    simp only [zero_add, Pi.smul_apply, smul_eq_mul, Pi.single_apply, hH,
      neg_zero, add_zero, or_self]
    split_ifs <;> constructor <;> linarith
  have hB : RB h n 0 n 0 0 := ⟨by intro σ; simp, hR₀, hR₁⟩
  have hSizej : 4 * h + 4 ≤ nn h S.mT S.k j := hSize j hjk
  have h42 : 4 * h + 2 ≤ nn h S.mT S.k j := (by omega : 4 * h + 2 ≤ 4 * h + 4).trans hSizej
  have heq : expsG (averaged S U₀ j) z (hS S) x = expsG (V j) z h x := by
    refine expsG_local h42 (fun ρ w hw hw' => ?_) x
    rw [← hDown] at hw hw'
    obtain ⟨w', hw₀, hw₁, hw₂, rfl⟩ := box_site hSizej (base j) hB.1 hB.2.1 hB.2.2
      (boxBond_of_end h42 false (by simpa [ofs_zero] using hw) (by simpa [ofs_zero] using hw'))
    exact hBase j (Nat.le_succ _) ρ w' ⟨hw₀, hw₁, hw₂⟩
  change ‖expsG (averaged S U₀ j) z (hS S) x i‖ ≤ 1 / 2048
  rw [heq]
  let a := 2 * (α' * ((L ^ 2)⁻¹) ^ (n - j))
  let β := Real.sqrt N * a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hBox (w : Site (nn h S.mT S.k j))
      (hw : w ∈ boxR z (AxialReference.loB h) (fun _ => (h : ℤ))) :
      w ∈ boxR (img h (base j) j 0) (loD h) (hiD h (0 : Fin 4) 0) := by
    rw [hDown]
    obtain ⟨s, hs, rfl⟩ := hw
    refine ⟨s, fun ν => ?_, rfl⟩
    have hv := hs ν
    simp only [AxialReference.loB, loD, hiD] at hv ⊢
    split_ifs <;> constructor <;> omega
  have hP : PlaqBound (V j) (boxR z (AxialReference.loB h) (fun _ => (h : ℤ))) β := by
    intro μ ν w _ hw
    refine (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (hRec j (by exact lt_add_one j) 0 0 hB).2 μ ν w
      ⟨hBox _ hw.1, hBox _ hw.2.1, hBox _ hw.2.2.1, hBox _ hw.2.2.2⟩
  have ha' : a ≤ 2 * α' := by
    dsimp only [a]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right hα' (pow_le_one₀ (by positivity)
        (inv_le_one_of_one_le₀ (one_le_pow₀ hL₁)))) (by positivity)
  have hProd : 6 * (h : ℝ) ^ 2 * β ≤ 1 / 4096 := by
    have hAlpha : α' ≤ 1 / (4096 * C) := hαδ.trans (min_le_right _ _)
    have hMul := (le_div_iff₀ (show 0 < 4096 * C by positivity)).1 hAlpha
    have hle := mul_le_mul_of_nonneg_left ha' (show 0 ≤ 6 * (h : ℝ) ^ 2 * Real.sqrt N by positivity)
    dsimp only [β, C] at *
    nlinarith only [hMul, hle, hα']
  exact small_expsG_of_box (V j) ((VBchain_mem h S.mT S.k G hGc U₀ hU j).gauge) z h hβ hP hProd x i

/-- The reference regularity controls the path exponents at all the
centres used by a determining block, including its lower levels. -/
theorem smallBaseTransports_of_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l < S.k, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      RegularField S hG U₀ α → SmallBaseTransports S U₀ := by
  obtain ⟨δ,hδ,hChart⟩ := smallBaseTransports_of_local_plaquettes G hGc h hh
  refine ⟨δ,hδ,?_⟩
  intro S hS hSize hRM U₀ α hα hαδ hU
  exact hChart S hS hSize hRM U₀ α hα hαδ hU.1 Set.univ (AdmissibilityPlaquettesOn.of_regular hG S U₀ α hU)

/-- The chart neighbourhood from the plaquettes of its positive averaging regions. -/
theorem admissibilityChartAtZero_of_local_plaquettes (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l < S.k, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      LatticeKappa.IsGField G U₀ → ∀ W : Set Fine[S],
        AdmissibilityPlaquettesOn S U₀ W α → AdmissibilityChartAtZero S U₀ := by
  obtain ⟨δ,hδ,hChart⟩ := smallBaseTransports_of_local_plaquettes G hGc h hh
  exact ⟨δ,hδ,fun S hS hSize hRM U₀ α hα hαδ hU W hLocal =>
    admissibilityChartAtZero_of_smallBaseTransports S U₀
      (hChart S hS hSize hRM U₀ α hα hαδ hU W hLocal)⟩

/-- The chart neighbourhood in the actual regularity and separation hypotheses. -/
theorem admissibilityChartAtZero_of_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h →
      (∀ l < S.k, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ δ →
      RegularField S hG U₀ α → AdmissibilityChartAtZero S U₀ := by
  obtain ⟨δ, hδ, hBase⟩ := smallBaseTransports_of_regular G hGc hG h hh
  exact ⟨δ, hδ, fun S hS hSize hRM U₀ α hα hαδ hU =>
    admissibilityChartAtZero_of_smallBaseTransports S U₀ (hBase S hS hSize hRM U₀ α hα hαδ hU)⟩

end

end CoreLean.RetainedGauge
