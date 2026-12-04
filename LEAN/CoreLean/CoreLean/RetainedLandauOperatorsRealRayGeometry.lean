import CoreLean.RetainedLandauOperatorsRealRays
import CoreLean.BlockFormBumpCube

/-! Transfer the real averaging-cone condition from local real
logarithm charts to the physical gauge field. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete Filter
  MultiscaleAverages RelativeAverage SFLocality SFBounds SFBox SmallFieldBlocks
  BlockFormDirichlet.LayerBump BlockHolonomies
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

private theorem retained_landau_RayLie_gauge {n : ℕ} [NeZero n]
    (V : Config N n) (u : Site n → GLN) (hu : ∀ x, u x ∈ G.carrier)
    {y : Site n} {i : Fin 4} {h : ℕ}
    (hg : GoodAt V y h) (hg' : GoodAt V (cPlus y i h) h)
    (hR : QLie.RayLie G V y i h) : QLie.RayLie G (V.gauge u) y i h := by
  intro B hB
  let v (x : Site n) := (u x)⁻¹
  let E := AdF v B
  have hE (i : Fin 4) (x : Site n) : E i x ∈ G.lie :=
    GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (hu x)) (hB i x)
  have hLin : Tendsto (fun t : ℝ => (t : ℂ) • E) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => (t : ℂ) • E) := Complex.continuous_ofReal.smul continuous_const
    simpa only [Complex.ofReal_zero, zero_smul] using hc.tendsto 0
  have hu' (x : Site n) (X : Mat) : ‖Ad (u x) X‖ ≤ 2 * ‖X‖ := by
    rw [SupportCont.opNorm_Ad_unitary (G.unitary _ (hu x))]
    linarith [norm_nonneg X]
  filter_upwards [hR E hE, hLin.eventually (eventually_goodAt hg),
    hLin.eventually (eventually_goodAt hg')] with t ht h₁ h₂
  have he := relAvg_gauge V u ((t : ℂ) • E) y i h (hu' y) (hu' (cPlus y i h))
    hg.expsG_le h₁.expsG_le hg'.expsG_le h₂.expsG_le
  have hAd : AdF u ((t : ℂ) • E) = (t : ℂ) • B := by
    funext μ z
    change Ad (u z) ((t : ℂ) • Ad ((u z)⁻¹) (B μ z)) = (t : ℂ) • B μ z
    rw [Ad_smul, ← Ad_mul, mul_inv_cancel]
    simp [Ad]
  rw [hAd] at he
  rw [relLog_of_relAvg (u y) he]
  exact GaugeGroup.Ad_mem_lie (hu y) ht

private theorem retained_landau_QGoodLie_gauge {h m k : ℕ}
    (V : Config N (nn h m k 0)) (u : Site (nn h m k 0) → GLN) (hu : ∀ x, u x ∈ G.carrier) :
    ∀ j ≤ k, ∀ i y, SFCov.QGood1 h m k V j i y → QLie.QGoodLie G h m k V j i y →
      QLie.QGoodLie G h m k (V.gauge u) j i y := by
  intro j
  induction j with
  | zero => intros; trivial
  | succ j ih =>
      intro hj i y hGood hReal
      obtain ⟨hg, hg', _, hGoodR⟩ := hGood
      obtain ⟨hR, hRec⟩ := hReal
      rw [QLie.QGoodLie, SFCov.Mpow_gauge h m k V u j (by omega)]
      exact ⟨retained_landau_RayLie_gauge _ _ (fun _ => hu _) hg hg' hR,
        fun ρ x hx hx' => ih (by omega) ρ x (hGoodR ρ x ⟨hx,hx'⟩) (hRec ρ x hx hx')⟩

private theorem retained_landau_QGoodLie_local {h m k : ℕ}
    (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) {U V : Config N (nn h m k 0)} :
    ∀ j i y, ConeB h m k (fun ρ x => U ρ x = V ρ x) j i y →
      QLie.QGoodLie G h m k U j i y → QLie.QGoodLie G h m k V j i y := by
  intro j
  induction j with
  | zero => intros; trivial
  | succ j ih =>
      intro i y hLoc hReal
      obtain ⟨hRay, hRec⟩ := hReal
      refine ⟨?_, fun ρ z hz hz' => ih ρ z (hLoc ρ z ⟨hz,hz'⟩) (hRec ρ z hz hz')⟩
      intro B hB
      have e := relLog_fun_local (h := h) (y := up h m k j y) (μ := i)
        (V := Mpow h m k (fun _ => True) logM U j)
        (V' := Mpow h m k (fun _ => True) logM V j)
        (by have := hn j; omega)
        (fun ρ z hz hz' => Mpow_local hn U V j ρ z (hLoc ρ z ⟨hz,hz'⟩))
      filter_upwards [hRay B hB] with t ht
      exact congrFun e ((t : ℂ) • B) ▸ ht

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
-- The real local logarithm is taken after choosing a unitary gauge on each layer box.
/-- Under the scaled plaquette bounds the real cone condition holds on
every layer of the actual gauge field. -/
theorem retained_landau_QGoodLie_of_plaquettes_on (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : SeqDom, S.L = L →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (V : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G V →
      ∀ εp : ℝ, 0 ≤ εp → εp ≤ ε₀ →
      ∀ D : Set (Site (SequenceAverages.N0 S)),
      (∀ c : LBond S, 0 < c.scale → rowBox S c ⊆ D) →
      (∀ j ≤ S.k, PlaqBoundHS V (S.toDomSeq.Ω j ∩ D)
        (εp * (a0 S / sp S.L S.k j)^2)) →
      ∀ c : LBond S,
        SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1) →
        QLie.QGoodLie G (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1) := by
  classical
  obtain ⟨d, hd, hGood⟩ := QGoodLie_of_region ((L - 1) / 2) (by omega)
    G hGc (NeZero.pos N) hG
  obtain ⟨r, hr, hLog⟩ := exp_lie_of_mem (N := N) G hGc
  let K := 19 * Real.sqrt N * (L : ℝ)^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨min (d / 2) (min r (1 / 32)) / (K + 1), by positivity, ?_⟩
  intro S hSL hn hRM V hV εp hεp hε₀ D hD hP c hCone
  by_cases hc : c.scale = 0
  · rcases c with ⟨⟨j, y, i⟩, hLayer⟩
    change j = 0 at hc
    subst j
    trivial
  have hKp : K * εp ≤ min (d / 2) (min r (1 / 32)) := by
    have h := (le_div_iff₀ (show 0 < K + 1 by positivity)).mp hε₀
    linarith
  have hsmall : 12 * Real.sqrt N * (S.L : ℝ)^2 * εp ≤ 1 / 4 := by
    have h := hKp.trans ((min_le_right _ _).trans (min_le_right _ _))
    dsimp [K] at h
    rw [← hSL] at h
    nlinarith only [h, show 0 ≤ Real.sqrt N * (S.L : ℝ)^2 * εp by positivity]
  have hcpos := Nat.pos_of_ne_zero hc
  have hbox (x : Site (SequenceAverages.N0 S)) (hx : x ∈ rowBox S c) :
      x ∈ S.toDomSeq.Ω (c.scale - 1) ∩ D := ⟨rowBox_mem_prev S hRM c hx, hD c hcpos hx⟩
  obtain ⟨u, hu, hlogs⟩ := rowBox_gauge_logs_on_box S V hV hεp hsmall c hcpos fun i j x hx =>
    hP _ ((Nat.sub_le _ _).trans c.property.1) i j x
      ⟨hbox _ hx.1, hbox _ hx.2.1, hbox _ hx.2.2.1, hbox _ hx.2.2.2⟩
  let ε := K * εp
  have hε : 0 ≤ ε := mul_nonneg hK hεp
  obtain ⟨X, hX, hAtZero, hXnorm⟩ := exists_config_log_of_box S (rowIndex_mem S c) (V.gauge u)
    (ε := ε) fun e he => by
    obtain ⟨_, he₀, he₁⟩ := Finset.mem_filter.mp he
    obtain ⟨Y, hY, hy⟩ := hlogs ⟨e.1,e.2,true⟩ (Xc_subset_rowBox S c he₀) (Xc_subset_rowBox S c he₁)
    refine ⟨Y, hY, ?_⟩
    simpa only [ε, K, hSL] using hy
  have hVg : LatticeKappa.IsGField G (V.gauge u) := fun i x =>
    G.carrier.mul_mem (G.carrier.mul_mem (hu x) (hV i x)) (G.carrier.inv_mem (hu _))
  have hReal (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : X i x ∈ G.lie := by
    by_cases he : (x,i) ∈ Bq S c.scale (initialFine S c) c.1.2.2
    · obtain ⟨heq, hbound⟩ := hX (x,i) he
      have hL' : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      refine hLog (X i x) (hbound.trans ?_) ?_
      · exact (mul_le_of_le_one_right hε (inv_le_one_of_one_le₀ (one_le_pow₀ hL'))).trans
          (hKp.trans ((min_le_right _ _).trans (min_le_left _ _)))
      · change cfgX X i x ∈ G.carrier
        rw [← heq]
        exact hVg i x
    · rw [hAtZero (x,i) he]
      exact G.zero_mem_lie
  have hεd : ε < d := (hKp.trans (min_le_left _ _)).trans_lt (by linarith)
  have hRealNorm := hGood S (by simp [hS, hSL]) hn (rowIndex_mem S c) hε hεd hReal hXnorm
  change QLie.QGoodLie G (hS S) S.mT S.k (cfgX X) c.scale c.1.2.2
    (crd S c.scale (S.ef (initialFine S c))) at hRealNorm
  rw [ef_initialFine S c] at hRealNorm
  have hLocal := coneB_Xc S hn (P := fun i x => cfgX X i x = (V.gauge u) i x)
    (rowIndex_mem S c) fun i x hx hx' => by
      have he : (x,i) ∈ Bq S c.scale (initialFine S c) c.1.2.2 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,hx'⟩
      exact (hX (x,i) he).1.symm
  rw [ef_initialFine S c] at hLocal
  have hRealG := retained_landau_QGoodLie_local (G := G) hn _ _ _ hLocal hRealNorm
  have hConeG := SFCov.QGood1_gauge_unitary V u (fun x => G.unitary _ (hu x))
    c.scale c.property.1 _ _ hCone
  have heq : (V.gauge u).gauge (fun x => (u x)⁻¹) = V := by
    funext i x
    simp only [Config.gauge, inv_inv]
    group
  have hR := retained_landau_QGoodLie_gauge (V.gauge u) (fun x => (u x)⁻¹)
    (fun x => G.carrier.inv_mem (hu x)) c.scale c.property.1 _ _ hConeG hRealG
  simpa only [heq] using hR

set_option maxRecDepth 4096 in
/-- The second-order layer coefficient is real at the actual gauge
field under the uniform scaled plaquette threshold. -/
theorem retained_landau_C2_mem_lie_of_plaquettes_on (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : SeqDom, S.L = L →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (V : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G V →
      ∀ εp : ℝ, 0 ≤ εp → εp ≤ ε₀ →
      ∀ D : Set (Site (SequenceAverages.N0 S)),
      (∀ c : LBond S, 0 < c.scale → rowBox S c ⊆ D) →
      (∀ j ≤ S.k, PlaqBoundHS V (S.toDomSeq.Ω j ∩ D)
        (εp * (a0 S / sp S.L S.k j)^2)) →
      ∀ c : LBond S,
        SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1) →
        ContDiffAt ℂ 2 (remMap S (fun _ => True) logM V c) 0 ∧
        ∀ A B : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
          (∀ i x, B i x ∈ G.lie) → C2 S (fun _ => True) logM V A B c ∈ G.lie := by
  obtain ⟨ε₀, hε₀, hReal⟩ := retained_landau_QGoodLie_of_plaquettes_on G hGc hG L hL
  refine ⟨ε₀, hε₀, ?_⟩
  intro S hSL hn hRM V hV εp hεp hε D hD hP c hGood
  have hCone := hReal S hSL hn hRM V hV εp hεp hε D hD hP c hGood
  have h := remMap_joint_analyticAt (E := ℂ) (p₀ := 0) (fun _ => V)
    (fun _ _ => analyticAt_const) hn c hGood
  have hCast : AnalyticAt ℂ (fun A : Form1 N (SequenceAverages.N0 S) => ((0 : ℂ), A)) 0 :=
    analyticAt_const.prod analyticAt_id
  have hAn : AnalyticAt ℂ (remMap S (fun _ => True) logM V c) 0 := h.comp_of_eq hCast rfl
  exact ⟨hAn.contDiffAt, retained_landau_C2_mem_lie_of_real_rays hG hGc V c hAn
    (retained_landau_remMap_lie_real_ray hG hGc V c hn hGood hCone)⟩


/-- The real cone condition with scaled plaquette bounds on the whole sequence. -/
theorem retained_landau_QGoodLie_of_plaquettes (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : SeqDom, S.L = L →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (V : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G V →
      ∀ εp : ℝ, 0 ≤ εp → εp ≤ ε₀ →
      (∀ j ≤ S.k, PlaqBoundHS V (S.toDomSeq.Ω j)
        (εp * (a0 S / sp S.L S.k j)^2)) →
      ∀ c : LBond S,
        SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1) →
        QLie.QGoodLie G (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1) := by
  obtain ⟨ε₀, hε₀, h⟩ := retained_landau_QGoodLie_of_plaquettes_on G hGc hG L hL
  exact ⟨ε₀, hε₀, fun S hSL hn hRM V hV εp hεp hε hP =>
    h S hSL hn hRM V hV εp hεp hε Set.univ (fun _ _ _ _ => Set.mem_univ _)
      (by simpa only [Set.inter_univ] using hP)⟩

/-- Reality of the second-order coefficient with scaled plaquette bounds
on the whole sequence. -/
theorem retained_landau_C2_mem_lie_of_plaquettes (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : SeqDom, S.L = L →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (V : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G V →
      ∀ εp : ℝ, 0 ≤ εp → εp ≤ ε₀ →
      (∀ j ≤ S.k, PlaqBoundHS V (S.toDomSeq.Ω j)
        (εp * (a0 S / sp S.L S.k j)^2)) →
      ∀ c : LBond S,
        SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1) →
        ContDiffAt ℂ 2 (remMap S (fun _ => True) logM V c) 0 ∧
        ∀ A B : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
          (∀ i x, B i x ∈ G.lie) → C2 S (fun _ => True) logM V A B c ∈ G.lie := by
  obtain ⟨ε₀, hε₀, h⟩ := retained_landau_C2_mem_lie_of_plaquettes_on G hGc hG L hL
  exact ⟨ε₀, hε₀, fun S hSL hn hRM V hV εp hεp hε hP =>
    h S hSL hn hRM V hV εp hεp hε Set.univ (fun _ _ _ _ => Set.mem_univ _)
      (by simpa only [Set.inter_univ] using hP)⟩

end

end CoreLean.WalkLocal
