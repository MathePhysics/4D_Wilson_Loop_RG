module

public import CoreLean.BlockFormBumpCube
public import CoreLean.MovedPlaquette
public import CoreLean.ParamBackground
public import CoreLean.RetainedLandauOperatorsRealRays
public import CoreLean.RetainedTripleSetAveraging
public import CoreLean.WilsonLoop.Core.RealAverages
public import CoreLean.WilsonLoop.GaugeGroup.Connected
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm

/-!
# Real averages at the admissible gauge fields

Core, `prop:parameter-field`(i), "real": at a gauge field whose quadruple is admissible on `Y(σ)` the averages at the rows of `Z(σ)` are real, if the constant of the cube domains is small, in terms of `L` and `G`. On the box of a row the field is a small complex move of a gauge field with small plaquettes, so its own plaquettes are small there, and in a gauge of the box it is the exponential of a small form with values in `𝔤`.

* `WalkLocal.exists_qGoodLie_of_row_plaquettes`: the real cone condition at one row from the plaquettes in its box. It is `retained_landau_QGoodLie_of_plaquettes_on` with the hypothesis on the box of the row in place of that on the boxes of all rows.
* `WalkLocal.plaqBoundHS_rowBox_of_background`: the plaquettes of the field in the box of a row.
* `WalkLocal.exists_hasRealAverages_of_admissible`: **the averages are real at the admissible gauge fields**.
-/

@[expose] public section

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

omit [NeZero N] in
/-- The real cone condition of a step at a gauge transform by a real gauge transformation. -/
theorem rayLie_gauge {n : ℕ} [NeZero n]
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

omit [NeZero N] in
/-- The real cone condition at a gauge transform by a real gauge transformation. -/
theorem qGoodLie_gauge {h m k : ℕ}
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
      exact ⟨rayLie_gauge _ _ (fun _ => hu _) hg hg' hR,
        fun ρ x hx hx' => ih (by omega) ρ x (hGoodR ρ x ⟨hx,hx'⟩) (hRec ρ x hx hx')⟩

omit [NeZero N] in
/-- The real cone condition reads the configuration in the cone of its bond only. -/
theorem qGoodLie_congr {h m k : ℕ}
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

/-- **The real cone condition at one row** of a gauge field from the scaled plaquettes in the box of this row. -/
theorem exists_qGoodLie_of_row_plaquettes (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ S : SeqDom, S.L = L →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ (V : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G V →
      ∀ εp : ℝ, 0 ≤ εp → εp ≤ ε₀ → ∀ c : LBond S,
        (0 < c.scale → PlaqBoundHS V (rowBox S c) (εp * (a0 S / sp S.L S.k (c.scale - 1)) ^ 2)) →
        SFCov.QGood1 (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1) →
        QLie.QGoodLie G (hS S) S.mT S.k V c.scale c.1.2.2 (crd S c.scale c.1.2.1) := by
  classical
  obtain ⟨d, hd, hGood⟩ := QGoodLie_of_region ((L - 1) / 2) (by omega)
    G hGc (NeZero.pos N) hG
  obtain ⟨r, hr, hLog⟩ := exp_lie_of_mem (N := N) G hGc
  let K := 19 * Real.sqrt N * (L : ℝ)^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨min (d / 2) (min r (1 / 32)) / (K + 1), by positivity, ?_⟩
  intro S hSL hn V hV εp hεp hε₀ c hP hCone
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
  obtain ⟨u, hu, hlogs⟩ := rowBox_gauge_logs_on_box S V hV hεp hsmall c hcpos (hP hcpos)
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
  have hRealG := qGoodLie_congr (G := G) hn _ _ _ hLocal hRealNorm
  have hConeG := SFCov.QGood1_gauge_unitary V u (fun x => G.unitary _ (hu x))
    c.scale c.property.1 _ _ hCone
  have heq : (V.gauge u).gauge (fun x => (u x)⁻¹) = V := by
    funext i x
    simp only [Config.gauge, inv_inv]
    group
  have hR := qGoodLie_gauge (V.gauge u) (fun x => (u x)⁻¹)
    (fun x => G.carrier.inv_mem (hu x)) c.scale c.property.1 _ _ hConeG hRealG
  simpa only [heq] using hR

/-- **The plaquettes of a gauge field in the box of a row**, if the field is a small move of gauge fields with small plaquettes. -/
theorem plaqBoundHS_rowBox_of_background {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))} (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {V : Config N (SequenceAverages.N0 S)} {εp α₁ : ℝ} {trivial : Prop}
    (hεp : 0 ≤ εp) (hα₁ : 0 ≤ α₁) (hsm : Real.sqrt N * εp ≤ 1 / 512) (hα₁s : α₁ ≤ 1 / 512) (hV : RetainedTripleSetBackground (G := G) Z V εp α₁ trivial) (c : retainedTripleSetRows (S := S) Z) :
    PlaqBoundHS V (rowBox S c.val) ((εp + 10 * α₁) * (a0 S / sp S.L S.k (c.val.scale - 1)) ^ 2) := by
  classical
  have hx : c.val.val.2.1 ∈ retainedTripleSetEnlargement (S := S) Z := retainedTripleSet_mem_enlargement c.property (by rw [dist_self]; exact (a0_pos S).le)
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := (Nat.mul_le_mul_right S.L (show 2 ≤ 4 by decide)).trans hRM
  obtain ⟨U, X, hUX, -, hP, hVal, hD⟩ := hV c.val.val.2.1 hx
  obtain ⟨C, hC⟩ : ∃ C : Set (Site (SequenceAverages.N0 S)), C = S.ef ⁻¹' retainedTripleSetCube (S := S) c.val.val.2.1 := ⟨_, rfl⟩
  rw [← hC] at hUX hP hVal hD
  have hsub : rowBox S c.val ⊆ C := fun z hz ↦ by rw [hC]; exact (retainedTripleSet_row_box (S := S) hRM₂ c hz).2
  obtain ⟨U', hU'⟩ : ∃ U' : Config N (SequenceAverages.N0 S), U' = fun i z ↦ if z ∈ SequenceOperators.bondsOf C i then U i z else 1 := ⟨_, rfl⟩
  have hG' : LatticeKappa.IsGField G U' := fun i z ↦ by
    rw [hU']
    beta_reduce
    split_ifs with hz
    · exact (hUX i z hz).1
    · exact G.carrier.one_mem
  have hUb : ∀ i z, z ∈ C → z + unit _ i ∈ C → U' i z = U i z := fun i z h₀ h₁ ↦ by
    rw [hU']
    exact ite_eq_left (show z ∈ SequenceOperators.bondsOf C i from ⟨h₀, h₁⟩)
  have hVb : ∀ i z, z ∈ C → z + unit _ i ∈ C → V i z = MovedPlaquette.move U' X 1 i z := fun i z h₀ h₁ ↦ by
    rw [(hUX i z ⟨h₀, h₁⟩).2.2]
    change expU (Complex.I • X i z) * U i z = expU (Complex.I • (((1 : ℝ) : ℂ) • X i z)) * U' i z
    rw [Complex.ofReal_one, one_smul, hUb i z h₀ h₁]
  obtain ⟨a, haDef⟩ : ∃ a : ℝ, a = (S.L : ℝ) ^ (c.val.scale - 1) := ⟨_, rfl⟩
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha : 1 ≤ a := by rw [haDef]; exact one_le_pow₀ hL₁
  have hq : a0 S / sp S.L S.k (c.val.scale - 1) = 1 / a := by
    rw [haDef]
    change eta S.L S.k / ((S.L : ℝ) ^ (c.val.scale - 1) * eta S.L S.k) = _
    have h₁ := (eta_pos (k := S.k) S.Lpos).ne'
    have h₂ : (S.L : ℝ) ^ (c.val.scale - 1) ≠ 0 := (pow_pos (zero_lt_one.trans_le hL₁) _).ne'
    field_simp
  have hΩ : ∀ z ∈ rowBox S c.val, z ∈ S.toDomSeq.Ω (c.val.scale - 1) := fun z hz ↦ rowBox_mem_prev S hRM c.val hz
  have hsc : ∀ z ∈ rowBox S c.val, a ≤ (S.L : ℝ) ^ S.toDomSeq.sc z := fun z hz ↦ by
    rw [haDef]
    exact pow_le_pow_right₀ hL₁ ((S.toDomSeq.mem_iff z _).1 (hΩ z hz))
  have hone : ∀ i j z, z ∈ rowBox S c.val → z + unit _ j ∈ C → z + unit _ i ∈ C → z + unit _ j + unit _ i ∈ C → a * ‖X i z‖ ≤ α₁ ∧ a ^ 2 * ‖Ad (U j z) (X i (z + unit _ j)) - X i z‖ ≤ α₁ := by
    intro i j z hz h₁ h₂ h₃
    have h : (S.L : ℝ) ^ S.toDomSeq.sc z * ‖X i z‖ + ((S.L : ℝ) ^ S.toDomSeq.sc z) ^ 2 * ‖Ad (U j z) (X i (z + unit _ j)) - X i z‖ ≤ α₁ := hD i j z ⟨hsub hz, h₁, h₂, h₃⟩
    have ha₀ : 0 ≤ a := zero_le_one.trans ha
    have hs₀ : 0 ≤ (S.L : ℝ) ^ S.toDomSeq.sc z := ha₀.trans (hsc z hz)
    have k₁ : a * ‖X i z‖ ≤ (S.L : ℝ) ^ S.toDomSeq.sc z * ‖X i z‖ := mul_le_mul_of_nonneg_right (hsc z hz) (norm_nonneg _)
    have k₂ : a ^ 2 * ‖Ad (U j z) (X i (z + unit _ j)) - X i z‖ ≤ ((S.L : ℝ) ^ S.toDomSeq.sc z) ^ 2 * ‖Ad (U j z) (X i (z + unit _ j)) - X i z‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha₀ (hsc z hz) 2) (norm_nonneg _)
    have p₁ : 0 ≤ (S.L : ℝ) ^ S.toDomSeq.sc z * ‖X i z‖ := mul_nonneg hs₀ (norm_nonneg _)
    have p₂ : 0 ≤ ((S.L : ℝ) ^ S.toDomSeq.sc z) ^ 2 * ‖Ad (U j z) (X i (z + unit _ j)) - X i z‖ := mul_nonneg (pow_nonneg hs₀ 2) (norm_nonneg _)
    exact ⟨by linarith only [h, k₁, p₂], by linarith only [h, k₂, p₁]⟩
  have hval : ∀ i z, z ∈ rowBox S c.val → z + unit _ i ∈ rowBox S c.val → a * ‖X i z‖ ≤ α₁ := by
    intro i z hz hz'
    exact (mul_le_mul_of_nonneg_right (hsc z hz) (norm_nonneg _)).trans (hVal i z ⟨hsub hz, hsub hz'⟩)
  intro μ ν z hz
  obtain ⟨z₀, z₁, z₂, z₃⟩ := hz
  have z₃' : z + unit _ ν + unit _ μ ∈ rowBox S c.val := by rw [add_right_comm]; exact z₃
  have hplaq : plaq V μ ν z = plaq (MovedPlaquette.move U' X 1) μ ν z :=
    SmallPlaquettes.plaq_congr V (MovedPlaquette.move U' X 1) μ ν z (hVb μ z (hsub z₀) (hsub z₁)) (hVb ν _ (hsub z₁) (hsub z₃)) (hVb μ _ (hsub z₂) (hsub z₃')) (hVb ν z (hsub z₀) (hsub z₂))
  have hplaqU : plaq U' μ ν z = plaq U μ ν z :=
    SmallPlaquettes.plaq_congr U' U μ ν z (hUb μ z (hsub z₀) (hsub z₁)) (hUb ν _ (hsub z₁) (hsub z₃)) (hUb μ _ (hsub z₂) (hsub z₃')) (hUb ν z (hsub z₀) (hsub z₂))
  have hb : hs (((plaq U' μ ν z : GLN) : Mat) - 1) ≤ εp * (1 / a) ^ 2 := by
    rw [hplaqU, ← hq]
    exact hP (c.val.scale - 1) ((Nat.sub_le _ _).trans c.val.property.1) μ ν z ⟨⟨hsub z₀, hΩ _ z₀⟩, ⟨hsub z₁, hΩ _ z₁⟩, ⟨hsub z₂, hΩ _ z₂⟩, ⟨hsub z₃, hΩ _ z₃⟩⟩
  have hcov : ∀ i j, z + unit _ j ∈ C → z + unit _ i ∈ C → z + unit _ j + unit _ i ∈ C → a ^ 2 * ‖MovedPlaquette.Dcov U' X 1 j i z‖ ≤ α₁ := by
    intro i j h₁ h₂ h₃
    have h := (hone i j z z₀ h₁ h₂ h₃).2
    rw [← hUb j z (hsub z₀) h₁] at h
    simpa only [MovedPlaquette.Dcov, Complex.ofReal_one, _root_.inv_one, one_smul] using h
  have h := MovedPlaquette.moved_plaquette G (NeZero.pos N) U' hG' X μ ν z (η := 1) (a := a) (ρ := α₁) (α₀ := εp) one_pos ha hεp hα₁ hb
    (hval μ z z₀ z₁) (hval ν _ z₁ z₃) (hval μ _ z₂ z₃') (hval ν z z₀ z₂) (hcov ν μ (hsub z₁) (hsub z₂) (hsub z₃)) (hcov μ ν (hsub z₂) (hsub z₁) (hsub z₃')) hsm hα₁s
  rw [hplaq, hq]
  calc hs (((plaq (MovedPlaquette.move U' X 1) μ ν z : GLN) : Mat) - 1)
      = hs ((((plaq (MovedPlaquette.move U' X 1) μ ν z : GLN) : Mat) - ((plaq U' μ ν z : GLN) : Mat)) + (((plaq U' μ ν z : GLN) : Mat) - 1)) := by rw [sub_add_sub_cancel]
    _ ≤ hs (((plaq (MovedPlaquette.move U' X 1) μ ν z : GLN) : Mat) - ((plaq U' μ ν z : GLN) : Mat)) + hs (((plaq U' μ ν z : GLN) : Mat) - 1) := hs_add_le _ _
    _ ≤ 10 * α₁ * (1 / a) ^ 2 + εp * (1 / a) ^ 2 := add_le_add (h.1.trans h.2) hb
    _ = (εp + 10 * α₁) * (1 / a) ^ 2 := by ring

/-- **The averages at the rows of `Z(σ)` are real at a gauge field whose quadruple is admissible on `Y(σ)`**, if the constant of the cube domains is small in terms of `L` and `G`. -/
theorem exists_hasRealAverages_of_admissible [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mT → 2 ≤ S.mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ) →
      ∀ {Ω : Set (Tor (ellT S.L S.mT))} (hD : WalkBridge.GridDirichlet S hM hR Ω) (ccube cE γ β : ℝ) (RW RX m n : ℕ) (Yc σ : Set (Tor (ellT S.L S.mT))), 0 ≤ ccube → ccube ≤ c₀ → ∀ Φ : WalkFamilies.Quad S N,
        WalkFamilies.Admissible hD RW (WalkFamilies.QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (WalkFamilies.YSigma (S := S) m n Yc σ) Φ → LatticeKappa.IsGField G Φ.U →
        HasRealAverages (S := S) G (WalkFamilies.ZSigma hD m n Yc σ) Φ.U := by
  obtain ⟨ε₁, hε₁, hcone⟩ := exists_qGoodLie_of_row_plaquettes G G.isClosed_mats hG L hL
  obtain ⟨a, ha, hlevels⟩ := retainedTripleSet_average_levels_lie G G.isClosed_mats G.isConnected_carrier L hL (ε := 1) one_pos
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hN₀ : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  obtain ⟨b, hbDef⟩ : ∃ b : ℝ, b = min (min a ε₁) (1 / 512) := ⟨_, rfl⟩
  have hb : 0 < b := by rw [hbDef]; exact lt_min (lt_min ha hε₁) (by norm_num)
  have hba : b ≤ a := by rw [hbDef]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hbε : b ≤ ε₁ := by rw [hbDef]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hb5 : b ≤ 1 / 512 := by rw [hbDef]; exact min_le_right _ _
  have hden : 0 < 20 * (L : ℝ) ^ 4 * (Real.sqrt N + 1) := by positivity
  refine ⟨b / (20 * (L : ℝ) ^ 4 * (Real.sqrt N + 1)), div_pos hb hden, ?_⟩
  intro S hSL hmT hmM hM hR h12 Ω hD ccube cE γ β RW RX m n Yc σ hc₀ hc Φ hadm hU
  have hmain : 20 * (L : ℝ) ^ 4 * (Real.sqrt N + 1) * ccube ≤ b := by
    rw [mul_comm]
    exact (le_div_iff₀ hden).1 hc
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL₁
  have h42 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL₁ (by norm_num)
  have h43 : (L : ℝ) ^ 3 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL₁ (by norm_num)
  have q₄ : 20 * ((L : ℝ) ^ 4 * ccube) ≤ b := by
    have h := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 20 * (L : ℝ) ^ 4) hN₀) hc₀
    linarith only [hmain, h]
  have qN : 20 * (Real.sqrt N * ((L : ℝ) ^ 4 * ccube)) ≤ b := by
    have h := mul_nonneg (by positivity : (0 : ℝ) ≤ 20 * (L : ℝ) ^ 4) hc₀
    linarith only [hmain, h]
  have q₂ : (L : ℝ) ^ 2 * ccube ≤ (L : ℝ) ^ 4 * ccube := mul_le_mul_of_nonneg_right h42 hc₀
  have q₃ : (L : ℝ) ^ 3 * ccube ≤ (L : ℝ) ^ 4 * ccube := mul_le_mul_of_nonneg_right h43 hc₀
  have q₀ : ccube ≤ (L : ℝ) ^ 2 * ccube := le_mul_of_one_le_left hc₀ hL2
  have p₂ : 0 ≤ (L : ℝ) ^ 2 * ccube := mul_nonneg (by positivity) hc₀
  have hRM : 4 * S.L ≤ S.R * S.L ^ S.mM := ((Nat.mul_le_mul_right S.L (show 4 ≤ 12 by decide)).trans hR).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hn := nn_ge_of S S.three_le_L hmT
  have hBg : RetainedTripleSetBackground (G := G) (WalkFamilies.ZSigma hD m n Yc σ) Φ.U (10 * (S.L : ℝ) ^ 2 * ccube) ((S.L : ℝ) ^ 2 * ccube) False :=
    WalkFamilies.triple_background hD hR h12 (by linarith only [q₀, q₂, q₄, hb5, p₂]) hadm False not_false
  have hε₀ : 0 ≤ 10 * (S.L : ℝ) ^ 2 * ccube := by rw [hSL]; linarith only [p₂]
  have hα₀ : 0 ≤ (S.L : ℝ) ^ 2 * ccube := by rw [hSL]; exact p₂
  have hgood : ∀ c : retainedTripleSetRows (S := S) (WalkFamilies.ZSigma hD m n Yc σ), SFCov.QGood1 (hS S) S.mT S.k Φ.U c.val.scale c.val.1.2.2 (crd S c.val.scale c.val.1.2.1) := fun c ↦
    retainedTripleSet_good_average_row G S hn Φ.U c.val 1 (hlevels S hSL hmM hRM (WalkFamilies.ZSigma hD m n Yc σ) Φ.U _ _ False hε₀ (by rw [hSL]; linarith only [q₄, hba, mul_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 4) hc₀]) hα₀
      (by rw [hSL]; linarith only [q₃, q₄, hba, mul_nonneg (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 4) hc₀]) hBg c)
  refine hasRealAverages_of_QGoodLie hG hn hU hgood fun c ↦ ?_
  have hsN : Real.sqrt N * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ 1 / 512 := by
    have h₁ : Real.sqrt N * ((L : ℝ) ^ 2 * ccube) ≤ Real.sqrt N * ((L : ℝ) ^ 4 * ccube) := mul_le_mul_of_nonneg_left q₂ hN₀
    have h₂ : 0 ≤ Real.sqrt N * ((L : ℝ) ^ 2 * ccube) := mul_nonneg hN₀ p₂
    rw [hSL]
    linarith only [h₁, h₂, qN, hb5]
  have hP := plaqBoundHS_rowBox_of_background hRM hε₀ hα₀ hsN (by rw [hSL]; linarith only [q₂, q₄, hb5, p₂]) hBg c
  exact hcone S hSL hn Φ.U hU _ (by linarith only [hε₀, hα₀]) (by rw [hSL]; linarith only [q₂, q₄, hbε, p₂]) c.val (fun _ ↦ hP) (hgood c)

end

end CoreLean.WalkLocal

end
