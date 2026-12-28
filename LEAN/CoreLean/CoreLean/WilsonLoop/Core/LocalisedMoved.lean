module

public import CoreLean.SS6c
public import CoreLean.BGA2
public import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm
public import CoreLean.WilsonLoop.Core.NormsContinuous
public import CoreLean.WilsonLoop.Core.SupportFieldCast
public import CoreLean.WilsonLoop.Core.MinimalSequenceDepth
public import CoreLean.WilsonLoop.Core.LocalisedComparison
public import CoreLean.WilsonLoop.Core.ComplexData
public import CoreLean.WilsonLoop.Core.SupportMoved

/-!
# The configurations of the walks at a complex configuration

Core, `def:component-weight`(v), and the proof of `lem:component-weight`(iv), "The configurations of the walks at the pair": let `F` be a field which on a union
`Y ⊆ Ω_n` of cubes of the side `M_c a_{n+1}` is regular and in the axial gauge, and let `X` be the minimal configuration on `Y` for its averages
(`transportedMinimiser`). For a form `Z` with values in `𝔤^c` of size `t` there are a form `𝒜(Z)` and a transformation `w(Z)`, holomorphic in `Z`, `0` and `1` at
`Z = 0`, of the order `t` in the unit `a_n` away from the complement of `Y`, such that `(e^{ia₀𝒜(Z)}X)^{w(Z)}` has the data `cData` of `e^{iZ}F` on the layers of `Y`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks DomainSeq SeqDom SequenceAverages SequenceIndex MultiscaleAverages SequenceOperators PairConcrete RetainedGauge RetainedVariational WalkLocal BlockFormDirichlet

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The complex data on the bonds of the layers of a sequence. -/
def cDataLayer {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (Ω : Finset (Site S.size)) (n : ℕ) (hn : n + 1 ≤ S.k)
    (V : Config N (nn S.blockRadius S.mT S.k 0)) (c : LBond D.toSeqDom) : GLN :=
  cData S Ω n hn V c.scale c.1.2.2 (D.lbondSite c)

theorem cDataLayer_toLBond {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (Ω : Finset (Site S.size)) (n : ℕ) (hn : n + 1 ≤ S.k)
    (V : Config N (nn S.blockRadius S.mT S.k 0)) {j : ℕ} (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) (hb : b ∈ D.layerBonds j hj) :
    cDataLayer D Ω n hn V (D.toLBond hj b hb) = cData S Ω n hn V j b.1 b.2 := by
  rw [cDataLayer, D.lbondSite_toLBond]
  rfl

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} [NeZero N]

/-- **The configurations `(e^{ia₀𝒜(Z)}X)^{w(Z)}` of a walk at the configurations `e^{iZ}F`** (Core, `def:component-weight`(v) and `lem:component-weight`(iv), proof, "The
configurations of the walks at the pair"): `X` is the minimal configuration for the averages of `F` on `Y`; the form `𝒜(Z)` and the transformation `w(Z)` are
holomorphic for `‖Z‖ < cL^{-(n+1)}` and have the bounds with `C`; the data on the layers are those of `e^{iZ}F`; and for small `Z` with values in `𝔤` the
configuration is the minimal configuration for the averages of the gauge field `e^{iZ}F`. -/
structure IsMovedMinimiser {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R) (Y : Finset (Site S.size))
    (n : ℕ) (hn : n + 1 ≤ S.k) (F : GField G S.size) (c C : ℝ) (𝒜 : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom))
    (w : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN) : Prop where
  form_zero : 𝒜 0 = 0
  gauge_zero : w 0 = fun _ => 1
  moved :
    let X := D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)
    let X₁ : Config N (SequenceAverages.N0 D.toSeqDom) := (X.extend 1).toConfig.cast D.size_eq_N0
    let D' := D.boundarySeq P Y n hn
    ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, Z ρ z ∈ G.lieC) → ∀ t : ℝ, 0 < t → t ≤ c → ‖Z‖ < t * ((S.L : ℝ) ^ (n + 1))⁻¹ →
        AnalyticAt ℂ 𝒜 Z ∧ (∀ x, AnalyticAt ℂ (fun Z' => (w Z' x : Mat)) Z) ∧ (∀ μ x, 𝒜 Z μ x ∈ G.lieC) ∧ (∀ x, w Z x ∈ G.complexified) ∧
        (∀ x, ‖((w Z x : GLN) : Mat) - 1‖ ≤ C * t) ∧
        (∀ (μ : Fin 4) (x : Site S.size), (∀ z ∉ Y, (2 * S.L ^ (P.eMc + 2) + 2) * S.L ^ (n + 1) ≤ dinf x z) →
          sp S.L S.k n * ‖𝒜 Z μ (x.cast D.size_eq_N0)‖ ≤ C * t ∧
          (∀ ν, sp S.L S.k n ^ 2 * ‖Dfw (aC D.toSeqDom) X₁ ν (𝒜 Z μ) (x.cast D.size_eq_N0)‖ ≤ C * t) ∧
          sp S.L S.k n ^ 3 * ‖Ds2 (aC D.toSeqDom) X₁ (D1 (aC D.toSeqDom) X₁ (𝒜 Z)) μ (x.cast D.size_eq_N0)‖ ≤ C * t) ∧
        ∀ b ∈ retainedLayerBonds D'.toSeqDom (D'.toSeqDom.ef '' (Site.cast D'.size_eq_N0 '' (Y : Set (Site S.size)))),
          layerData D'.toSeqDom ((AverageHolo.moveC X₁ (aC D.toSeqDom • 𝒜 Z)).gauge (w Z)) b =
            cDataLayer D' (D.Ω (n + 1)) n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z) b
  real :
    let X := D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)
    let X₁ : Config N (SequenceAverages.N0 D.toSeqDom) := (X.extend 1).toConfig.cast D.size_eq_N0
    let D' := D.boundarySeq P Y n hn
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, Z ρ z ∈ G.lie) → ‖Z‖ < δ →
        ∀ F' : GField G S.size, (F'.cast S.size_eq_nn).toConfig = AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z →
          IsRegularData P.hr D' Y (transportedData S P.hr P.𝔱 (D.Ω (n + 1)) n hn (fieldAverage S P.hr (n + 1) hn F')
            (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F')) P.a₁v ∧
          restrictSupport D'.toSeqDom (Site.cast D'.size_eq_N0 '' (Y : Set (Site S.size))) ((AverageHolo.moveC X₁ (aC D.toSeqDom • 𝒜 Z)).gauge (w Z)) =
            (D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn F') (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F')).toSupported
              D'.toSeqDom D'.size_eq_N0

/-- **The axial gauge of the determining blocks is the axial gauge of the mean rule**, the converse of `axialOnBlock_of_isAxialGauge_mean_of_meanChains`. -/
theorem DomainSeq.isAxialGauge_mean_of_axialOnBlock {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {F : GField G S.size} (hF : D.MeanChains hr F)
    (h : ∀ p : BPt D.toSeqDom, RetainedGaugedBound.AxialOnBlock D.toSeqDom p (F.toConfig.cast D.size_eq_N0)) :
    D.IsAxialGauge (TransportRule.mean S hr hG) hr F := by
  intro x n hn
  have hk := D.toDomSeq.sc_le x
  refine Subtype.ext ((TransportRule.mean_chainStep_eq_transportFromParent D hr hG (hF x) hn).trans ?_)
  have hp := D.determiningBlockOfFine_scale x
  refine h (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)) n (hn.trans_eq hp.symm) _ ?_
  have h1 := (D.ef_mem_Δy_determiningBlockOfFine_iff ((S.cells n (hn.le.trans hk)).centre ((S.cells n (hn.le.trans hk)).cubeOf x)) x).2
    (Scales.cubeOf_centre_cubeOf _ hk hn.le x)
  rw [D.ef_eq_emb, Site.cast_symm_cast] at h1
  exact (D.levelPoint_cast (hn.le.trans hk) _).symm ▸ h1

namespace MinimiserConstants

/-- **The configuration of a walk at a complex configuration** (see the module documentation). -/
theorem exists_localised_moved [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ c C C' : ℝ, 0 < c ∧ 0 < C ∧ 0 < C' ∧
    ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.eMc = eMc → P.𝔱 = TransportRule.mean S P.hr P.hG → P.M₁ = K.M₁ → P.a₀v = K.a₀v → P.a₁v = K.a₁v →
    eMc + 5 ≤ e → ∀ (_ : K.eM₁ ≤ S.mT + S.k) {n : ℕ} (hn : n + 1 ≤ S.k), D.Ω (n + 2) = ∅ →
    ∀ {Y : Finset (Site S.size)}, (∀ hg : eMc + (n + 1) ≤ S.mT + S.k, (S.grid (eMc + (n + 1)) hg).IsUnion Y) → Y ⊆ D.Ω n →
    ∀ {F : GField G S.size} {α : ℝ}, 0 < α → α ≤ c → SupportField.restrict Y F ∈ plaqFields D Y α →
      (∀ x ∈ Y, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1) →
    ∃ 𝒜 w, IsMovedMinimiser D P Y n hn F c C 𝒜 w ∧
      D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F) ∈
        regularFields (D.boundarySeq P Y n hn) Y P.hG (C' * α) ∧
      ∀ x : Site S.size, (∀ z ∉ Y, (2 * S.L ^ (P.eMc + 2) + 2) * S.L ^ (n + 1) ≤ dinf x z) → x ∈ (D.boundarySeq P Y n hn).Ω n := by
  intro K hK
  by_cases hL : 3 ≤ L ∧ Odd L
  swap
  · exact ⟨0, fun _ _ => ⟨1, 1, 1, one_pos, one_pos, one_pos, fun {S} hS => absurd ⟨hS ▸ S.three_le_L, hS ▸ S.odd_L⟩ hL⟩⟩
  obtain ⟨hL3, hLo⟩ := hL
  have hcx : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
  obtain ⟨m₁, R₂, ϱ, cL, CL, hm₁, hcL, hCL, HL⟩ := exists_moved_of_critical (SeqDom.torus L hLo hL3) hG G.isClosed_mats G.isConnected_carrier 2
  obtain ⟨cs, hcs, Hmix⟩ := exists_norm_fieldAverage_sub_transportedData_le (N := N) hG hr L
  obtain ⟨r₂, C₂, hr₂, hC₂, Hreg⟩ := exists_isRegularData_of_fieldAverage_close hG hr L
  obtain ⟨cd, Kd, hcd, hKd, Hd⟩ := exists_cData_moved (N := N) hG hcx hr L
  obtain ⟨ρ₁, hρ₁, Hlog⟩ := Metric.eventually_nhds_iff.1 G.eventually_logM_mem_lieC_of_mem_complexified
  have hrg := regAvgSmallConst_pos G hr.pos hLo.pos
  have hra := avgDomainConst_pos (N := N) hr.pos hLo.pos
  have hrp := hr.pos
  set ρ₀ : ℝ := min ρ₁ r with hρ₀d
  have hρ₀ : 0 < ρ₀ := lt_min hρ₁ hrp
  refine ⟨m₁ + R₂ + ⌈ϱ⌉₊ + K.eM₁ + K.R₂ + 30, fun eMc heMc₀ => ?_⟩
  have hB1 := K.one_le_B₃
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hLo.pos)
  set A₀ : ℝ := max 1 (4 * (59 * Real.sqrt N)) * (L : ℝ) ^ 2 with hA₀
  have hA1 : 1 ≤ A₀ := one_le_mul_of_one_le_of_one_le (le_max_left _ _) hL2
  set T₀ : ℝ := 2 * (L : ℝ) ^ 2 + 2 * A₀ + 2 * Kd with hT₀
  have hT1 : 1 ≤ T₀ := by linarith only [hT₀, hL2, hA1, hKd]
  set Q : ℝ := K.B₃ * (C₂ * T₀) + 4 * A₀ with hQ
  have hX1 : 1 ≤ C₂ * T₀ := one_le_mul_of_one_le_of_one_le hC₂ hT1
  have hX2 : C₂ * T₀ ≤ K.B₃ * (C₂ * T₀) := le_mul_of_one_le_left (zero_le_one.trans hX1) hB1
  have hQ1 : 1 ≤ Q := by linarith only [hQ, hX1, hX2, hA1]
  have hTX : T₀ ≤ C₂ * T₀ := le_mul_of_one_le_left (zero_le_one.trans hT1) hC₂
  have hQT : T₀ ≤ Q := by linarith only [hQ, hTX, hX2, hA1]
  have hQX : C₂ * T₀ ≤ Q := by linarith only [hQ, hX2, hA1]
  have hQA : 4 * A₀ ≤ Q := by linarith only [hQ, hX1, hX2]
  have hQB : K.B₃ * (C₂ * T₀) ≤ Q := by linarith only [hQ, hA1]
  have ha₁ := K.a₁v_pos
  set κ : ℝ := min (min (min cL cs) (min r₂ K.a₁v)) (min (min (avgDomainConst N r L) (regAvgSmallConst G r L)) (min (cd / 2) (min (K.a₀v / CL) (regAvgSmallConst G r L / CL)))) with hκ
  have hκ0 : 0 < κ := lt_min (lt_min (lt_min hcL hcs) (lt_min hr₂ ha₁)) (lt_min (lt_min hra hrg) (lt_min (half_pos hcd) (lt_min (div_pos K.a₀v_pos hCL) (div_pos hrg hCL))))
  set θ : ℝ := min cd (min (cL / (4 * Kd)) (min (1 / (2 * Kd)) (ρ₀ / (2 * Kd)))) with hθ
  have hθ0 : 0 < θ := lt_min hcd (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨min (κ / Q) θ, CL * (2 * Kd), Q, lt_min (div_pos hκ0 (one_pos.trans_le hQ1)) hθ0, by positivity, one_pos.trans_le hQ1, ?_⟩
  intro S hSL e he R _ D P hPr hPe hPt hPM hPa₀ hPa₁ hee heM₁ n hn hΩ Y hYu hYΩ F α hα hαc hFr hFax
  have hαθ : α ≤ θ := hαc.trans (min_le_right _ _)
  replace hαc : α ≤ κ / Q := hαc.trans (min_le_left _ _)
  obtain ⟨r', hr', hG', 𝔱, e', he', hle, hR, M', a, b⟩ := P
  dsimp only at hPr hPe hPt hPM hPa₀ hPa₁
  obtain rfl := hPr.symm
  obtain rfl := hPe.symm
  obtain rfl := hPM.symm
  obtain rfl := hPa₀.symm
  obtain rfl := hPa₁.symm
  change 𝔱 = TransportRule.mean S hr' hG' at hPt
  subst hPt
  subst hSL
  set X := D.transportedMinimiser ⟨r, hr', hG', TransportRule.mean S hr' hG', eMc, he', hle, hR, K.M₁, K.a₀v, K.a₁v⟩ Y n hn (fieldAverage S hr' (n + 1) hn F)
    (fieldAverage S hr' n (Nat.le_of_succ_le hn) F) with hXd
  let X₁ : Config N (SequenceAverages.N0 D.toSeqDom) := (X.extend 1).toConfig.cast D.size_eq_N0
  -- the numbers
  have hQα : Q * α ≤ κ := by rw [mul_comm]; exact (le_div_iff₀ (one_pos.trans_le hQ1)).1 hαc
  have hα0 := hα.le
  have k : ∀ {y : ℝ}, y ≤ Q → y * α ≤ κ := fun h => (mul_le_mul_of_nonneg_right h hα0).trans hQα
  have hακ : α ≤ κ := by simpa only [one_mul] using k hQ1
  have hκcL : κ ≤ cL := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκcs : κ ≤ cs := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκr₂ : κ ≤ r₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκa₁ : κ ≤ K.a₁v := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκa : κ ≤ avgDomainConst N r S.L := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hκg : κ ≤ regAvgSmallConst G r S.L := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκd₂ : κ ≤ cd / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκd : κ ≤ cd := hκd₂.trans (half_le_self hcd.le)
  have hκC₀ : CL * κ ≤ K.a₀v := by
    rw [mul_comm]
    exact (le_div_iff₀ hCL).1 ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hκCg : CL * κ ≤ regAvgSmallConst G r S.L := by
    rw [mul_comm]
    exact (le_div_iff₀ hCL).1 ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hAα0 : 0 ≤ A₀ * α := by positivity
  have hTα : T₀ * α = 2 * ((S.L : ℝ) ^ 2 * α) + 2 * (A₀ * α) + 2 * (Kd * α) := by rw [hT₀]; ring
  have hKα0 : 0 ≤ Kd * α := by positivity
  have hLα0 : 0 ≤ (S.L : ℝ) ^ 2 * α := by positivity
  have hCTα : 0 ≤ C₂ * (T₀ * α) := by positivity
  have hBa : K.B₃ * K.a₁v < K.a₀v := by
    have h1 := K.two_mul_B₃_mul_a₁v_le
    have h2 : 0 < K.B₃ * K.a₁v := mul_pos (one_pos.trans_le hB1) ha₁
    linarith only [h1, h2]
  -- the sizes of the blocks
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have h3L := S.three_le_L
  have hLp : 0 < S.L := S.L_pos
  have hKR := K.twentyOne_mul_le_R₂
  have hKe2 := K.two_le_eM₁
  have hple : ∀ {a b : ℕ}, a ≤ b → S.L ^ a ≤ S.L ^ b := fun h => Nat.pow_le_pow_right hLp h
  have hblk : ∀ {R₀ m : ℕ}, R₀ + m ≤ eMc → R₀ * S.L ^ m ≤ S.L ^ eMc := fun {R₀ m} h =>
    calc R₀ * S.L ^ m ≤ S.L ^ R₀ * S.L ^ m := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ = S.L ^ (R₀ + m) := (pow_add _ _ _).symm
      _ ≤ _ := hple h
  have hMc : K.R₂ * S.L ^ K.eM₁ ≤ S.L ^ eMc := hblk (by omega)
  have hMc₁ : (R₂ + 1) * S.L ^ m₁ ≤ S.L ^ eMc := hblk (by omega)
  have hTen : ∀ {m : ℕ}, m + 3 ≤ eMc → 10 * S.L ^ m < S.L ^ S.mT := fun {m} h => by
    have h27 : 3 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left h3L 3
    calc 10 * S.L ^ m < S.L ^ 3 * S.L ^ m := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hLp _)
      _ = S.L ^ (3 + m) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have hLe : S.L ≤ S.L ^ eMc := Nat.le_self_pow (by omega) _
  have hRM' : 2 * S.L ≤ 27 * S.L ^ eMc := by omega
  have hR2 : 2 ≤ K.R₂ * S.L ^ K.eM₁ := (by omega : 2 ≤ K.R₂).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
  -- the localised sequence with its supports
  set D' : DomainSeq S eMc he' 27 := D.boundarySeq ⟨r, hr', hG', TransportRule.mean S hr' hG', eMc, he', hle, hR, K.M₁, K.a₀v, K.a₁v⟩ Y n hn with hD'
  have hM₁ : 0 < K.M₁ := pow_pos hLp _
  have hgr : eMc + 1 ≤ S.mT + S.k := by omega
  have hYn := hYu (by omega)
  have hYu' : (S.grid (eMc + 1) hgr).IsUnion Y := hYn.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have hm₁k : m₁ ≤ S.mT + S.k := by omega
  let WK : D'.Support K.eM₁ heM₁ K.R₂ := localisedSeqSupport (D := D) (heMc_le := hle) (hR := hR)
    (hYu'.of_dvd (Scales.grid_side_dvd _ _ (by omega))) (fun _ => hYu') hM₁ hMc
  let Wm : D'.Support m₁ hm₁k (R₂ + 1) := localisedSeqSupport (D := D) (heMc_le := hle) (hR := hR)
    (hYu'.of_dvd (Scales.grid_side_dvd _ _ (by omega))) (fun _ => hYu') hM₁ hMc₁
  have hsub : ∀ i, D'.Ω i ⊆ D.Ω i := fun i => boundarySeq_Ω_subset i
  have hD'2 : ∀ i, n + 2 ≤ i → D'.Ω i = ∅ := fun i hi => Finset.subset_empty.1 ((hsub i).trans ((D.Ω_anti hi).trans_eq hΩ))
  have hcol : SupportCollar D'.toSeqDom (Site.cast D'.size_eq_N0 '' (Y : Set (Site S.size))) := WK.supportCollar hR2
  have hΩ1 : D'.Ω 1 ⊆ Y := WK.Ω_one_subset
  set U := SupportField.restrict Y F with hU
  have hUF : ∀ E : GField G S.size, EqOnBondsIn Y (U.extend E) F := fun E b hb => SupportField.extend_of_mem E U hb
  have hUe : U.extend F = F := SupportField.extend_restrict F
  -- the mixed data of the averages of `F`
  set V' : Data G S := transportedData S hr' (TransportRule.mean S hr' hG') (D.Ω (n + 1)) n hn (fieldAverage S hr' (n + 1) hn F) (fieldAverage S hr' n hnk F) with hV'
  have hcase : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, i ≤ n ∨ i = n + 1 := fun i hi b hb => by
    by_contra h
    have h2 := (D'.mem_layerBonds.1 hb).1
    rw [hD'2 i (by omega)] at h2
    exact h2.elim (Finset.notMem_empty _) (Finset.notMem_empty _)
  have hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∈ Y → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ Y →
      ‖((fieldAverage S hr' i hi (U.extend F) b.1 b.2 : GLN) : Mat) - (V' i b.1 b.2 : GLN)‖ ≤ A₀ * α := by
    intro i hi b hb h1 h2
    rw [hUe]
    obtain ⟨h0, h3, h4⟩ := D'.mem_layerBonds.1 hb
    rcases hcase i hi b hb with h | rfl
    · have h10 : (S.L : ℝ) ^ 2 * α ≤ cs := (k (by linarith only [hQT, hT₀, hA1, hL2, hKd])).trans hκcs
      have h8 : (S.cells i hi).centre b.2 ∈ D.Ω n ∩ Y := Finset.mem_inter.2 ⟨hYΩ h1, h1⟩
      have h9 : (S.cells i hi).centre (b.2 + unit _ b.1) ∈ D.Ω n ∩ Y := Finset.mem_inter.2 ⟨hYΩ h2, h2⟩
      refine le_of_le_of_eq (Hmix rfl D (by omega) n hn hΩ (fun _ => hYn.of_dvd (Scales.grid_side_dvd _ _ (by omega))) hFax hα0 h10
        (fun j _ hj x ν ρ hx => by
          have h7 := plaqDev_extend_le_of_mem_plaqFields D hα0 hFr F (hj.trans hn) (hx.trans (Finset.inter_comm _ _).le)
          rwa [hUe] at h7) h b.1 b.2 h8 h9) ?_
      rw [hA₀]
      ring
    · rw [hV', transportedData_succ (Scales.mem_bondsMeeting.2 (h0.imp (fun h => hsub _ h) fun h => hsub _ h)), sub_self, norm_zero]
      exact hAα0
  have hVreg : IsRegularData hr' D' Y V' (C₂ * (T₀ * α)) :=
    Hreg rfl (D := D) (D' := D') hRM' hsub WK (by omega) (by omega) subset_rfl hα0 hFr F V' hAα0 hdev
      (by linarith only [hTα, hAα0, hKα0]) (by linarith only [hTα, hLα0, hKα0]) ((k hQT).trans hκr₂)
  -- the localised minimiser
  have hCTa : C₂ * (T₀ * α) ≤ K.a₁v := by rw [← mul_assoc]; exact (k hQX).trans hκa₁
  have hWL : D'.ContainsLayerBlocks Y := WK.containsLayerBlocks hRM' hR2
  have hWO : D'.ContainsΩOneBonds Y := WK.containsΩOneBonds (by omega : 0 < K.R₂)
  have hO : MinimalOrbit hr' D' Y hG' K.a₀v K.a₁v K.B₃ :=
    hK D' ⟨rfl, by omega, hMc.trans (Nat.le_mul_of_pos_left _ (by omega)), hTen (by omega)⟩ heM₁ WK
  have hXeq : X = axialMinimiser hr' D' Y hG' (TransportRule.mean S hr' hG') K.a₀v K.a₁v V' :=
    transportedMinimiser_eq_axialMinimiser hRM' hWL hWO hO ha₁.le K.a₀v_pos.le K.a₀v_le_regAvgSmallConst _ _
  obtain ⟨hmin, hXax⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := TransportRule.mean S hr' hG') hRM' hWL hWO hO ha₁.le (hVreg.mono hCTa)
  have hXreg := axialMinimiser_mem_regularFields (𝔱 := TransportRule.mean S hr' hG') hRM' hWL hWO hO hCTα hCTa hVreg
  have hXcr := hmin.isCritical (by omega) (WK.supportCollar hR2) K.a₀v_pos K.a₀v_le_regAvgSmallConst hBa K.B₃_mul_a₁v_le_criticalMarginConst
    (regularFields_mono (mul_le_mul_of_nonneg_left hCTa (zero_le_one.trans hB1)) hXreg)
  rw [← hXeq] at hXax hXreg hXcr
  replace hXreg : X ∈ regularFields D' Y hG' (Q * α) := regularFields_mono (by
    have h1 := mul_le_mul_of_nonneg_right hQB hα0
    linarith only [h1]) hXreg
  have hQα0 : 0 < Q * α := mul_pos (one_pos.trans_le hQ1) hα
  have hQg := hQα.trans hκg
  -- the reblocked sequence
  have hme : m₁ ≤ eMc := by omega
  set D'' := D'.reblock m₁ hme with hD''
  have hRM'' : 2 * S.L ≤ 27 * S.L ^ (eMc - m₁) * S.L ^ m₁ := hRM'.trans_eq (DomainSeq.reblock_mul_pow S hme 27).symm
  have hcol'' : SupportCollar D''.toSeqDom (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size))) := hcol
  have hmT : m₁ ≤ D'.toSeqDom.mM := hme
  have hWW : (retainedBaseReblock D'.toSeqDom m₁ hmT (retained_base_cells hmT)).ef ⁻¹' S.toTorus Y = Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size)) := D''.ef_preimage_toTorus Y
  have hscv : ∀ Z : SupportField G Y, supportedConfigValue D''.toSeqDom (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size))) (Z.toSupported D''.toSeqDom D''.size_eq_N0) =
      (Z.extend 1).toConfig.cast D''.size_eq_N0 := fun Z => SupportField.supportedConfigValue_toSupported D''.toSeqDom D''.size_eq_N0 Z
  -- the data on the layers
  have hfib := (toSupported_mem_supported_iff (D := D'') hr' hRM'' hcol'' hG' hQα0.le hQg X).2 ⟨hXreg, hXcr.1.2⟩
  have hYu1 : (S.grid 1 (S.one_le_mT.trans le_self_add)).IsUnion Y := hYn.of_dvd (Scales.grid_side_dvd _ _ (by omega))
  have hVr : SupportedRegularData D''.toSeqDom (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size))) (V'.toLayer D'') (Q * α) :=
    (isRegularData_iff_supportedRegularData_of_le_avgDomainConst (D := D'') hr' hRM'' hΩ1 hYu1 (hQα.trans hκa)).1 (hVreg.mono (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hQX hα0))
  have hPF : ∀ y ν σ, plaqCorners y ν σ ⊆ Y → (plaqDev F (y, ν, σ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2 := fun y ν σ h => by
    have h7 := plaqDev_extend_le_of_mem_plaqFields D hα0 hFr F hnk (Finset.subset_inter h (h.trans hYΩ))
    rwa [hUe] at h7
  have hrowF : ∀ (F₁ : GField G S.size) (a : ℝ), 0 ≤ a → (S.L : ℝ) ^ 2 * a ≤ cd →
      (∀ y ν σ, plaqCorners y ν σ ⊆ Y → (plaqDev F₁ (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing n) ^ 2) → ∀ c ∈ retainedLayerBonds D''.toSeqDom (D''.toSeqDom.ef '' (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size)))),
      cDataLayer D'' (D.Ω (n + 1)) n hn (F₁.cast S.size_eq_nn).toConfig c = (transportedData S hr' (TransportRule.mean S hr' hG') (D.Ω (n + 1)) n hn (fieldAverage S hr' (n + 1) hn F₁) (fieldAverage S hr' n (Nat.le_of_succ_le hn) F₁)).toLayer D'' c ∧
      ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, Z ρ z ∈ G.lieC) → ∀ t : ℝ, 0 < t → t ≤ cd → ‖Z‖ < t * ((S.L : ℝ) ^ (n + 1))⁻¹ →
        cDataLayer D'' (D.Ω (n + 1)) n hn (AverageHolo.moveC (F₁.cast S.size_eq_nn).toConfig Z) c ∈ G.complexified ∧
        ‖((cDataLayer D'' (D.Ω (n + 1)) n hn (AverageHolo.moveC (F₁.cast S.size_eq_nn).toConfig Z) c : GLN) : Mat) - ((transportedData S hr' (TransportRule.mean S hr' hG') (D.Ω (n + 1)) n hn (fieldAverage S hr' (n + 1) hn F₁) (fieldAverage S hr' n (Nat.le_of_succ_le hn) F₁)).toLayer D'' c : GLN)‖ ≤ Kd * t ∧
        AnalyticAt ℂ (fun Z' => ((cDataLayer D'' (D.Ω (n + 1)) n hn (AverageHolo.moveC (F₁.cast S.size_eq_nn).toConfig Z') c : GLN) : Mat)) Z := by
    intro F₁ a ha0 hac₁ hP₁ c hc
    obtain ⟨⟨j, b, hb⟩, rfl⟩ := D''.layerBondEquiv.surjective c
    have hj : (j : ℕ) ≤ S.k := Fin.is_le j
    rw [DomainSeq.layerBondEquiv_apply] at hc ⊢
    obtain ⟨h1, h2⟩ := (D''.toLBond_mem_retainedLayerBonds_iff hj b hb).1 hc
    have h3 := hcase j hj b hb
    simp only [cDataLayer_toLBond, Data.toLayer_toLBond]
    refine Hd rfl (by omega) hn (D.Ω (n + 1)) (fun _ => hYn.of_dvd (Scales.grid_side_dvd _ _ (by omega))) (F := F₁) ha0
      hac₁ hP₁ (by omega) b.1 b.2 h1 h2 (h3.imp id fun h4 => ?_)
    have h5 := (D''.mem_layerBonds.1 hb).1
    have h6 : D''.Ω j ⊆ D.Ω (n + 1) := h4 ▸ hsub j
    exact Scales.mem_bondsMeeting.2 (h5.imp (fun h => h6 h) fun h => h6 h)
  have hLα : (S.L : ℝ) ^ 2 * α ≤ κ := k (by linarith only [hQT, hT₀, hA1, hL2, hKd])
  have hrow : ∀ c ∈ retainedLayerBonds D''.toSeqDom (D''.toSeqDom.ef '' (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size)))),
      cDataLayer D'' (D.Ω (n + 1)) n hn (F.cast S.size_eq_nn).toConfig c = V'.toLayer D'' c ∧
      ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, Z ρ z ∈ G.lieC) → ∀ t : ℝ, 0 < t → t ≤ cd → ‖Z‖ < t * ((S.L : ℝ) ^ (n + 1))⁻¹ →
        cDataLayer D'' (D.Ω (n + 1)) n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z) c ∈ G.complexified ∧
        ‖((cDataLayer D'' (D.Ω (n + 1)) n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z) c : GLN) : Mat) - (V'.toLayer D'' c : GLN)‖ ≤ Kd * t ∧
        AnalyticAt ℂ (fun Z' => ((cDataLayer D'' (D.Ω (n + 1)) n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z') c : GLN) : Mat)) Z := hrowF F α hα0 (hLα.trans hκd) hPF
  -- the deviation of the data
  classical
  set B : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → LBond D''.toSeqDom → Mat := fun Z c =>
    if c ∈ retainedLayerBonds D''.toSeqDom (D''.toSeqDom.ef '' (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size)))) then
      (1 / Complex.I : ℂ) • LogM ((cDataLayer D'' (D.Ω (n + 1)) n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z) c * (V'.toLayer D'' c)⁻¹ : GLN) : Mat)
    else 0 with hB
  have hB0 : B 0 = 0 := funext fun c => by
    by_cases hc : c ∈ retainedLayerBonds D''.toSeqDom (D''.toSeqDom.ef '' (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size))))
    · simp only [hB, ite_eq_left hc, AverageHolo.moveC_zero, (hrow c hc).1, mul_inv_cancel, Units.val_one, LogM_one, smul_zero, Pi.zero_apply]
    · simp only [hB, ite_eq_right hc, Pi.zero_apply]
  have hun : ∀ c, ‖(((V'.toLayer D'' c)⁻¹ : GLN) : Mat)‖ ≤ 1 := fun c => by
    have h1 := opNorm_unitary_mul _ 1 1 (G.unitary _ (G.carrier.inv_mem (Data.toLayer_mem D'' V' c))) (Submonoid.one_mem _)
    rw [mul_one, mul_one] at h1
    exact h1.trans_le opNorm_one_le
  have hdv₀ : ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, Z ρ z ∈ G.lieC) → ∀ t : ℝ, 0 < t → t ≤ θ → ‖Z‖ < t * ((S.L : ℝ) ^ (n + 1))⁻¹ →
      ∀ c ∈ retainedLayerBonds D''.toSeqDom (D''.toSeqDom.ef '' (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size)))),
      ‖((cDataLayer D'' (D.Ω (n + 1)) n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z) c * (V'.toLayer D'' c)⁻¹ : GLN) : Mat) - 1‖ ≤ Kd * t := fun Z hZ t ht htθ hZn c hc => by
    have h1 := ((hrow c hc).2 Z hZ t ht (htθ.trans (min_le_left _ _)) hZn).2.1
    rw [show ((cDataLayer D'' (D.Ω (n + 1)) n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z) c * (V'.toLayer D'' c)⁻¹ : GLN) : Mat) - 1 =
      (((cDataLayer D'' (D.Ω (n + 1)) n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z) c : GLN) : Mat) - (V'.toLayer D'' c : GLN)) * ((V'.toLayer D'' c)⁻¹ : GLN) by
        rw [sub_mul, Units.mul_inv, Units.val_mul]]
    exact ((norm_mul_le _ _).trans (mul_le_mul h1 (hun c) (norm_nonneg _) (by positivity))).trans_eq (mul_one _)
  have hBZ : ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, Z ρ z ∈ G.lieC) → ∀ t : ℝ, 0 < t → t ≤ θ → ‖Z‖ < t * ((S.L : ℝ) ^ (n + 1))⁻¹ →
      ‖B Z‖ ≤ 2 * Kd * t ∧ (∀ c, B Z c ∈ G.lieC) ∧ AnalyticAt ℂ B Z ∧
      ∀ c ∈ retainedLayerBonds D''.toSeqDom (D''.toSeqDom.ef '' (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size)))),
        expU (Complex.I • B Z c) * V'.toLayer D'' c = cDataLayer D'' (D.Ω (n + 1)) n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z) c := by
    intro Z hZ t ht htθ hZn
    have ht1 : Kd * t ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left (htθ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hKd.le
      exact h1.trans_eq (by field_simp)
    have ht2 : Kd * t < ρ₀ := by
      have h1 := mul_le_mul_of_nonneg_left (htθ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hKd.le
      have h2 : Kd * (ρ₀ / (2 * Kd)) = ρ₀ / 2 := by field_simp
      linarith only [h1, h2, hρ₀]
    have hdv := hdv₀ Z hZ t ht htθ hZn
    refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_, fun c => ?_, analyticAt_pi_iff.2 fun c => ?_, fun c hc => ?_⟩
    · by_cases hc : c ∈ retainedLayerBonds D''.toSeqDom (D''.toSeqDom.ef '' (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size))))
      · simp only [hB, ite_eq_left hc]
        have h1 := hdv c hc
        have h2 := RegularAverages.norm_LogM_le (h1.trans ht1)
        rw [norm_smul, one_div, norm_inv, Complex.norm_I, inv_one, one_mul]
        linarith only [h1, h2]
      · simp only [hB, ite_eq_right hc, norm_zero]
        positivity
    · by_cases hc : c ∈ retainedLayerBonds D''.toSeqDom (D''.toSeqDom.ef '' (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size))))
      · simp only [hB, ite_eq_left hc]
        refine (GaugeGroup.lieCSubmodule hG).smul_mem _ (Hlog (by rw [dist_eq_norm]; exact (hdv c hc).trans_lt (ht2.trans_le (min_le_left _ _))) _ ?_ rfl)
        exact G.complexified.mul_mem ((hrow c hc).2 Z hZ t ht (htθ.trans (min_le_left _ _)) hZn).1 (G.complexified.inv_mem (hcx (Data.toLayer_mem D'' V' c)))
      · simp only [hB, ite_eq_right hc]
        exact (GaugeGroup.lieCSubmodule hG).zero_mem
    · by_cases hc : c ∈ retainedLayerBonds D''.toSeqDom (D''.toSeqDom.ef '' (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size))))
      · simp only [hB, ite_eq_left hc, Units.val_mul]
        have h1 := ((hrow c hc).2 Z hZ t ht (htθ.trans (min_le_left _ _)) hZn).2.2
        exact ((analyticOnNhd_LogM _ ((hdv c hc).trans_lt (by linarith only [ht1]))).comp_of_eq (h1.fun_mul analyticAt_const) (Units.val_mul _ _).symm).fun_const_smul
      · simp only [hB, ite_eq_right hc]
        exact analyticAt_const
    · have h1 : expU (Complex.I • B Z c) = cDataLayer D'' (D.Ω (n + 1)) n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z) c * (V'.toLayer D'' c)⁻¹ := Units.ext (by
        simp only [hB, ite_eq_left hc]
        rw [expU_val, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul, exp_LogM ((hdv c hc).trans_lt (by linarith only [ht1]))])
      rw [h1, inv_mul_cancel_right]
  -- the moved minimiser
  have hϱ : ϱ ≤ ((27 * S.L ^ eMc : ℕ) : ℝ) :=
    (Nat.le_ceil ϱ).trans (Nat.cast_le.2 (((Nat.lt_pow_self S.one_lt_L).le.trans (hple (by omega : ⌈ϱ⌉₊ ≤ eMc))).trans (Nat.le_mul_of_pos_left _ (by omega))))
  have hMR : S.L * R₂ * S.L ^ m₁ ≤ S.L ^ eMc := by
    have h1 : R₂ * S.L ^ (m₁ + 1) ≤ S.L ^ eMc := hblk (by omega)
    calc S.L * R₂ * S.L ^ m₁ = R₂ * S.L ^ (m₁ + 1) := by rw [pow_succ]; ring
      _ ≤ _ := h1
  have hTor : 10 * S.L ^ eMc < S.L ^ S.mT := by
    have h27 : 3 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left h3L 3
    calc 10 * S.L ^ eMc < S.L ^ 3 * S.L ^ eMc := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hLp _)
      _ = S.L ^ (3 + eMc) := (pow_add _ _ _).symm
      _ ≤ _ := hple (by omega)
  have H₁ := HL D'.toSeqDom rfl hmT hMR le_rfl hϱ hTor hRM' (S.toTorus Y) ((Wm.reblock hme).retainedSupportWideCollar (Nat.lt_succ_self R₂))
    (by rw [hWW]; exact hcol'') _ hWW
  obtain ⟨𝒜, w, h𝒜0, hw0, H₂⟩ := H₁ (X.toSupported D''.toSeqDom D''.size_eq_N0) (V'.toLayer D'') (Q * α) hQα0
    (hQα.trans hκcL) (Data.toLayer_mem D'' V') hVr hfib.1
    ((supportedRegularField_toSupported_iff (D := D'') hG' _ X hQα0.le).2 hXreg) hXcr.2 _ (hscv X)
  -- the sites far from the complement of `Y` lie in `Ω'_n`
  have hdeep : ∀ x : Site S.size, (∀ z ∉ Y, (2 * S.L ^ (eMc + 2) + 2) * S.L ^ (n + 1) ≤ dinf x z) → x ∈ D'.Ω n := fun x hx => by
    have h1 : ∀ z ∉ Y, S.L ^ eMc + 2 * S.L ^ (eMc + 2) * S.L ^ n < dinf x z := fun z hz => by
      have h2 := hx z hz
      have h4 : 2 * S.L ^ (eMc + 2) * (S.L ^ n + S.L ^ n) ≤ 2 * S.L ^ (eMc + 2) * S.L ^ (n + 1) := Nat.mul_le_mul_left _ (by
        have h5 : 3 * S.L ^ n ≤ S.L ^ (n + 1) := by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ h3L
        omega)
      have h6 : 1 ≤ S.L ^ (n + 1) := pow_pos hLp _
      have h8 : S.L ^ eMc ≤ 2 * S.L ^ (eMc + 2) * S.L ^ n :=
        ((hple (by omega : eMc ≤ eMc + 2)).trans (Nat.le_mul_of_pos_left _ two_pos)).trans (Nat.le_mul_of_pos_right _ (pow_pos hLp _))
      rw [mul_add] at h4
      rw [add_mul] at h2
      omega
    have hyY : x ∈ Y := by
      by_contra h
      have h2 := h1 x h
      rw [dinf_self] at h2
      exact absurd h2 (Nat.not_lt_zero _)
    rw [hD', boundarySeq_Ω, minimalΩ_of_le n.le_succ]
    refine Finset.mem_inter.2 ⟨hYΩ hyY, mem_minimalDomain_of_distGE (Nat.add_le_add he' hnk) (distGE_singleton_right_iff.2 fun z hz => ?_)⟩
    have h2 := h1 z (Finset.mem_compl.1 hz)
    have h3 := minimalDepth_add_pow_le (S := S) (eMc := eMc) (M₁ := K.M₁) (hple (by omega)) n
    rw [dinf_comm]
    change minimalDepth S eMc K.M₁ n ≤ dinf x z - 1
    omega
  refine ⟨fun Z => 𝒜 (B Z), fun Z => w (B Z), ⟨(congrArg 𝒜 hB0).trans h𝒜0, (congrArg w hB0).trans hw0, fun Z hZ t ht htc hZn => ?_, ?_⟩, hXreg, hdeep⟩
  swap
  · -- the plaquettes of `e^{iZ}F` near `Z = 0`
    set Fc := (F.cast S.size_eq_nn).toConfig with hFc
    have hsn : 0 < S.spacing 0 / S.spacing n := div_pos (S.spacing_pos 0) (S.spacing_pos n)
    have hev : ∀ᶠ Z in nhds (0 : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat), ∀ q : Site (nn S.blockRadius S.mT S.k 0) × Fin 4 × Fin 4,
        hs (((plaq (AverageHolo.moveC Fc Z) q.2.1 q.2.2 q.1 : GLN) : Mat) - 1) <
          hs (((plaq Fc q.2.1 q.2.2 q.1 : GLN) : Mat) - 1) + α * (S.spacing 0 / S.spacing n) ^ 2 := by
      refine Filter.eventually_all.2 fun q => ?_
      have h1 := (RetainedSmallField.plaq_family_analyticAt (fun Z => AverageHolo.moveC Fc Z) (z := 0)
        (fun μ x => RelativeAverage.moveC_analyticAt Fc 0 μ x) q.2.1 q.2.2 q.1).continuousAt
      have h2 : ContinuousAt (fun Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat =>
          hs (((plaq (AverageHolo.moveC Fc Z) q.2.1 q.2.2 q.1 : GLN) : Mat) - 1)) 0 := continuous_hs.continuousAt.comp (h1.sub continuousAt_const)
      refine h2.eventually_lt continuousAt_const ?_
      rw [AverageHolo.moveC_zero]
      exact lt_add_of_pos_right _ (mul_pos hα (pow_pos hsn 2))
    obtain ⟨δ₁, hδ₁, hδ⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min δ₁ (α * ((S.L : ℝ) ^ (n + 1))⁻¹), lt_min hδ₁ (mul_pos hα (inv_pos.2 (pow_pos (by exact_mod_cast S.L_pos) _))), fun Z hZr hZδ F' hF' => ?_⟩
    have hZ : ∀ ρ z, Z ρ z ∈ G.lieC := fun ρ z => G.lie_subset_lieC (hZr ρ z)
    have hZn := hZδ.trans_le (min_le_right _ _)
    have hP₂ : ∀ y ν σ, plaqCorners y ν σ ⊆ Y → (plaqDev F' (y, ν, σ) : ℝ) ≤ 2 * α * (S.spacing 0 / S.spacing n) ^ 2 := fun y ν σ h => by
      have h1 := hδ (by rw [dist_zero_right]; exact hZδ.trans_le (min_le_left _ _)) (y.cast S.size_eq_nn, ν, σ)
      have h2 := hPF y ν σ h
      rw [← plaqDev_cast_apply_cast (e := S.size_eq_nn), coe_plaqDev] at h2 ⊢
      rw [hF']
      refine h1.le.trans ((add_le_add_left h2 _).trans_eq (by ring))
    set V₂ := transportedData S hr' (TransportRule.mean S hr' hG') (D.Ω (n + 1)) n hn (fieldAverage S hr' (n + 1) hn F') (fieldAverage S hr' n (Nat.le_of_succ_le hn) F')
      with hV₂d
    have hV₂ : ∀ c ∈ retainedLayerBonds D''.toSeqDom (D''.toSeqDom.ef '' (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size)))),
        cDataLayer D'' (D.Ω (n + 1)) n hn (AverageHolo.moveC Fc Z) c = V₂.toLayer D'' c := fun c hc => by
      have h1 := (hrowF F' (2 * α) (by positivity) (by linarith only [hLα, hκd₂]) hP₂ c hc).1
      rwa [hF'] at h1
    -- the data are regular
    have hreg₂ : IsRegularData hr' D' Y V₂ K.a₁v := by
      refine (Hreg rfl (D := D) (D' := D') hRM' hsub WK (by omega) (by omega) subset_rfl hα0 hFr F V₂ (β := A₀ * α + Kd * α) (by positivity)
        (fun i hi b hb h1 h2 => ?_) (ε := T₀ * α) (by linarith only [hTα, hAα0, hKα0]) (by linarith only [hTα, hLα0]) ((k hQT).trans hκr₂)).mono hCTa
      refine (norm_sub_le_norm_sub_add_norm_sub _ ((V' i b.1 b.2 : GLN) : Mat) _).trans (add_le_add (hdev i hi b hb h1 h2) ?_)
      have hb' : b ∈ D''.layerBonds i hi := hb
      have hc := (D''.toLBond_mem_retainedLayerBonds_iff hi b hb').2 ⟨h1, h2⟩
      have h3 := ((hrow _ hc).2 Z hZ α hα (hακ.trans hκd) hZn).2.1
      rw [hV₂ _ hc, Data.toLayer_toLBond, Data.toLayer_toLBond, norm_sub_rev] at h3
      exact h3
    refine ⟨hreg₂, ?_⟩
    -- the deviation is real
    obtain ⟨b1, b2, b3, b4⟩ := hBZ Z hZ α hα hαθ hZn
    have hBr : ∀ c, B Z c ∈ G.lie := fun c => by
      by_cases hc : c ∈ retainedLayerBonds D''.toSeqDom (D''.toSeqDom.ef '' (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size))))
      · simp only [hB, ite_eq_left hc]
        have h1 : cDataLayer D'' (D.Ω (n + 1)) n hn (AverageHolo.moveC Fc Z) c * (V'.toLayer D'' c)⁻¹ ∈ G.carrier := by
          rw [hV₂ c hc]
          exact G.carrier.mul_mem (Data.toLayer_mem D'' V₂ c) (G.carrier.inv_mem (Data.toLayer_mem D'' V' c))
        refine hr'.smul_logM_mem_lie h1 (((hdv₀ Z hZ α hα hαθ hZn c hc).trans ?_).trans (min_le_right ρ₁ r))
        have h2 := mul_le_mul_of_nonneg_left (hαθ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hKd.le
        have h3 : Kd * (ρ₀ / (2 * Kd)) = ρ₀ / 2 := by field_simp
        linarith only [h2, h3, hρ₀]
      · simp only [hB, ite_eq_right hc]
        exact GaugeGroup.zero_mem_lie G
    have hKQ : 2 * Kd * α ≤ Q * α := mul_le_mul_of_nonneg_right (by linarith only [hQT, hT₀, hA1, hL2]) hα0
    have hBc : ‖B Z‖ < cL := by
      have h1 := mul_le_mul_of_nonneg_left (hαθ.trans ((min_le_right _ _).trans (min_le_left _ _))) (by positivity : 0 ≤ 2 * Kd)
      have h2 : 2 * Kd * (cL / (4 * Kd)) = cL / 2 := by field_simp; ring
      linarith only [b1, h1, h2, hcL]
    obtain ⟨-, -, -, -, -, -, a7, -, a9⟩ := H₂ (B Z) hBc b2
    obtain ⟨-, -, -, r4, r5, r6⟩ := a9 hBr
    replace r6 := r6 (Q * α) le_rfl (b1.trans hKQ) (hQα.trans hκcL)
    set VZ := (AverageHolo.moveC X₁ (aC D.toSeqDom • 𝒜 (B Z))).gauge (w (B Z)) with hVZ
    have hCQ0 : 0 ≤ CL * (Q * α) := by positivity
    have hCQ := mul_le_mul_of_nonneg_left hQα hCL.le
    obtain ⟨U₂, hU₂⟩ : ∃ U₂ : SupportField G Y, U₂.toSupported D''.toSeqDom D''.size_eq_N0 =
        restrictSupport D''.toSeqDom (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size))) VZ := by
      have h1 := SupportField.range_toSupported (G := G) (D := Y) D''.toSeqDom D''.size_eq_N0
      exact (Set.ext_iff.1 h1 _).2 r6.1
    have hcon : U₂ ∈ constraintSet hr' D'' Y hG' (CL * (Q * α)) V₂ :=
      (toSupported_mem_supported_iff (D := D'') hr' hRM'' hcol'' hG' hCQ0 (hCQ.trans hκCg) U₂).1 (by
        rw [hU₂]
        refine ⟨?_, r6⟩
        exact (RetainedSmallField.supportedDataFibre_congr fun c hc => (b4 c hc).trans (hV₂ c hc)).le r4)
    have hUcr : IsCritical hr' D' Y hG' K.a₀v V₂ U₂ := ⟨⟨regularFields_mono (hCQ.trans hκC₀) hcon.1, hcon.2⟩,
      (congrArg (SupportedCriticalField D''.toSeqDom hG' (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size)))) hU₂).mpr r5⟩
    -- the axial gauge
    have hch : ∀ (Z : SupportField G Y) (a : ℝ), 0 ≤ a → a ≤ regAvgSmallConst G r S.L → Z ∈ regularFields D' Y hG' a → D''.MeanChains hr' (Z.extend 1) :=
      fun Z a ha0 hac hZ => meanChains_of_hasSmallPlaquettes ha0 hac fun i h1 hik =>
        HasSmallPlaquettes.of_mem_regularFields (D := D'') hG' ha0 hZ 1 hik ((D''.Ω_anti h1).trans hΩ1)
    have hax₂ : D''.IsAxialGauge (TransportRule.mean S hr' hG') hr' (X.extend 1) :=
      (isAxialGauge_congr (D := D'') hΩ1 fun _ hb => SupportField.extend_congr _ _ X hb).1 hXax
    have hin : InAxialGauge D''.toSeqDom .mean ((X.extend 1).toConfig.cast D''.size_eq_N0) ((U₂.extend 1).toConfig.cast D''.size_eq_N0) := by
      have h1 : InAxialGauge D''.toSeqDom .mean ((X.extend 1).toConfig.cast D''.size_eq_N0) VZ := a7
      have h2 : restrictSupport D''.toSeqDom (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size))) VZ =
          restrictSupport D''.toSeqDom (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size))) ((U₂.extend 1).toConfig.cast D''.size_eq_N0) := by
        rw [← hscv U₂, support_config_restrict, hU₂]
      exact retained_support_axial_congr (Site.cast D''.size_eq_N0 '' (Y : Set (Site S.size))) hcol'' hRM'' _ _ VZ _ rfl h2 h1
    have hblk₁ : ∀ p : BPt D''.toSeqDom, RetainedGaugedBound.AxialOnBlock D''.toSeqDom p ((X.extend 1).toConfig.cast D''.size_eq_N0) :=
      axialOnBlock_of_isAxialGauge_mean_of_meanChains hax₂ (hch X _ hQα0.le hQg hXreg)
    have hblk₂ : ∀ p : BPt D''.toSeqDom, RetainedGaugedBound.AxialOnBlock D''.toSeqDom p ((U₂.extend 1).toConfig.cast D''.size_eq_N0) :=
      axialOnBlock_of_inAxialGauge D''.toSeqDom _ _ hblk₁ hin
    have hax₃ : D''.IsAxialGauge (TransportRule.mean S hr' hG') hr' (U₂.extend 1) :=
      DomainSeq.isAxialGauge_mean_of_axialOnBlock (hch U₂ _ hCQ0 (hCQ.trans hκCg) hcon.1) hblk₂
    have hUax : D'.IsAxialGaugeOn Y (TransportRule.mean S hr' hG') hr' V₂ U₂ :=
      (isAxialGauge_congr (D := D'') hΩ1 fun _ hb => SupportField.extend_congr _ _ U₂ hb).1 hax₃
    have hfin := (eq_axialMinimiser_of_isCritical hRM' hWL hWO hO ha₁.le hreg₂ hUcr hUax).trans
      (transportedMinimiser_eq_axialMinimiser (D := D) (P := ⟨r, hr', hG', TransportRule.mean S hr' hG', eMc, he', hle, hR, K.M₁, K.a₀v, K.a₁v⟩) hRM' hWL hWO hO
        ha₁.le K.a₀v_pos.le K.a₀v_le_regAvgSmallConst _ _).symm
    rw [← hfin]
    exact hU₂.symm
  obtain ⟨b1, b2, b3, b4⟩ := hBZ Z hZ t ht (htc.trans (min_le_right _ _)) hZn
  have hBc : ‖B Z‖ < cL := by
    have h1 := mul_le_mul_of_nonneg_left (htc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) (by positivity : 0 ≤ 2 * Kd)
    have h2 : 2 * Kd * (cL / (4 * Kd)) = cL / 2 := by field_simp; ring
    linarith only [b1, h1, h2, hcL]
  obtain ⟨a1, a2, a3, a4, a5, a6, -, a8, -⟩ := H₂ (B Z) hBc b2
  have hCB : CL * ‖B Z‖ ≤ CL * (2 * Kd) * t := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b1 hCL.le
  refine ⟨a1.comp_of_eq b3 rfl, fun x => (a2 x).comp_of_eq b3 rfl, a3, a4, fun x => (a5 x).trans hCB, fun μ x hx => ?_, fun c hc => (a8 c hc).trans (b4 c hc)⟩
  have hxY : x ∈ D'.Ω n := hdeep x hx
  have hxΩ : D''.toSeqDom.ef (x.cast D''.size_eq_N0) ∈ D''.toSeqDom.Ω n := by
    rw [D''.ef_eq_emb, Site.cast_symm_cast]; exact D''.emb_mem_toSeqDom_Ω.2 hxY
  have hsp : sp S.L S.k n ≤ vectorBlockSpacing D''.toSeqDom (x.cast D''.size_eq_N0) := by
    rw [CoreLean.WalkFamilies.vectorBlockSpacing_eq_sp]
    exact D''.toSeqDom.sp_mono ((D''.toSeqDom.toDomSeq.mem_iff _ _).1 (D''.toSeqDom.mem_toDomSeq_Ω.2 hxΩ))
  have hsp0 : 0 ≤ sp S.L S.k n := (Lattices.sp_pos hLp n).le
  obtain ⟨d1, d2, d3⟩ := a6 μ (x.cast D''.size_eq_N0)
  exact ⟨((mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans d1).trans hCB,
    fun ν => ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsp0 hsp 2) (norm_nonneg _)).trans (d2 ν)).trans hCB,
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsp0 hsp 3) (norm_nonneg _)).trans d3).trans hCB⟩

end MinimiserConstants

end WilsonLoop

end CoreLean

end
