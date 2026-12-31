module

public import CoreLean.NearConj
public import CoreLean.WilsonLoop.Core.BoxPairConfigNear
public import CoreLean.WilsonLoop.Core.ChainBaseAssembly
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.TwoMoves

/-!
# The current of a chain configuration from its minimiser

Core, `lem:frame-base`(iii), `eq:background-bounds`, `eq:current-remainder`.
Expand the current before the two gauge transformations. The background
norm controls the linear term at the site, and the first differences on
the incident plaquettes control the remainder.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths Transports RetainedVariational SupportField SequenceIndex
  AverageHolo WalkLocal PairConcrete LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}
  {T : Finset (Site S.size)} {t m : ℝ} {Z : MinimiserCentre G S}
  {x : Site S.size} {μ : Fin 4}

omit [NeZero R] in
/-- The current before the two transformations. The unit at a neighbouring site
can be smaller by a factor of `L`. -/
private theorem chainCurrentForm (hGc : G.carrier ≤ G.complexified)
    (hRM : S.L ≤ R * S.L ^ e) (hU : restrict T Z.field ∈ regularFields D T hG t)
    (ht : 0 ≤ t) (htN : Real.sqrt N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512)
    {P : Form1 N S.size} (hP : ∀ ν y, P ν y ∈ G.lieC)
    (hsize : ∀ y, unitNorm Z.field.toConfig P (D.spacingAt y) y ≤ m + m)
    (hlin : D.spacingAt x ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) Z.field.toConfig
      (D1 (S.spacing 0 : ℂ) Z.field.toConfig P) μ x‖ ≤ m)
    (hm : (S.L : ℝ) ^ 2 * (m + m) ≤ 1 / (48 * Real.sqrt N))
    (hb : (μ, x) ∈ innerBondsIn T) :
    D.spacingAt x ^ 3 *
      ‖current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) P Z.field.toConfig) μ x‖ ≤
      (S.L : ℝ) ^ 3 * t + m + 512 * N * ((S.L : ℝ) ^ 2 * (m + m)) := by
  have ha := D.spacingAt_pos x
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hk := Nat.one_le_pow (D.toDomSeq.sc x) S.L S.L_pos
  have hsc := D.toDomSeq.sc_le_succ_of_dinf_le_pow
    (by rw [D.toDomSeq_RM]; exact_mod_cast hRM) ((dinf_add_unit x μ).trans hk)
  let j := D.toDomSeq.sc x - 1
  have hJ := ((restrict_mem_regularFields_iff _).1 hU).2 j
    ((Nat.sub_le _ _).trans (D.toDomSeq.sc_le x)) (μ, x) hb
    (mem_bondsIn.2 ⟨(D.toDomSeq.mem_iff x j).2 (Nat.sub_le _ _),
      (D.toDomSeq.mem_iff (x + unit _ μ) j).2 (Nat.sub_le_iff_le_add.2 hsc)⟩)
  have hJ' : D.spacingAt x ^ 3 * ‖current (S.spacing 0 : ℂ) hG Z.field.toConfig μ x‖ ≤
      (S.L : ℝ) ^ 3 * t := by
    have hsp : D.spacingAt x ≤ S.L * S.spacing j := by
      rw [← S.spacing_succ]; exact S.spacing_monotone (by unfold j; omega)
    have := S.spacing_pos j
    exact (mul_le_mul (pow_le_pow_left₀ ha.le hsp 3) hJ (norm_nonneg _)
      (by positivity)).trans_eq (by rw [mul_pow]; field_simp)
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hrem := pow_mul_norm_currentRemainder_expMul_le (A := 0) (c := P) (τ := 0)
    (a := D.spacingAt x) (t := (S.L : ℝ) ^ 2 * t) hG hGc Z.field.isGField_toConfig
    (S.spacing_monotone (Nat.zero_le _)) (fun _ _ ↦ (G.lieCSubmodule hG).zero_mem)
    (fun _ _ ↦ hP _ _) hb (fun _ _ _ _ ↦ unitNorm_zero.le)
    (fun ν _ y hy ↦ (unitNorm_le_sq_mul ha.le (D.spacingAt_pos y).le hL
      (D.spacingAt_le_mul_spacingAt hRM (by
        rcases mem_insert.1 hy with rfl | hy
        · simp
        exact (mem_singleton.1 hy) ▸ (dinf_sub_unit x ν).trans hk))).trans
          (mul_le_mul_of_nonneg_left (hsize y) (sq_nonneg _)))
    (fun ν hν y hy ↦ by
      have hpl := D.plaqDev_extend_le_of_mem_plaqCorners (x := x) hG ht hU Z.field
        (S.L_pos.trans_le hRM) hν (y := y) ((mem_insert.1 hy).elim
          (fun e ↦ e ▸ (mem_innerBondsIn.1 hb ν hν).1)
          fun e ↦ (mem_singleton.1 e) ▸ (mem_innerBondsIn.1 hb ν hν).2)
        (by rcases mem_insert.1 hy with rfl | hy
            · simp [plaqCorners]
            rw [mem_singleton.1 hy]; simp [plaqCorners])
      rw [extend_restrict] at hpl
      exact hpl)
    htN (by norm_num) (by rw [mul_zero, add_zero, le_div_iff₀ (by positivity)]
                          linarith only [htN]) hm
  rw [expMul_zero_left] at hrem
  rw [current_expMul]
  simp only [Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left norm_add₃_le (pow_pos ha 3).le).trans ?_
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add hJ' hlin) hrem

/-- The current of a minimiser at data moved by at most `δ`, after a transformation
whose adjoint action has norm at most `M`. Only bonds interior to the support are
needed in an interior setting of `lem:frame-base`(iii). -/
theorem DomainSeq.exists_chainBaseCurrent [CompactSpace G.carrier]
    (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
    ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R),
      2 * S.L ≤ R * S.L ^ e →
    ∀ {T : Finset (Site S.size)}, D.HasCollar T →
    ∀ {Z : MinimiserCentre G S} {V : ComplexData N S} {a₀v t δ : ℝ},
      D.IsMinimiserAtDefined hG T a₀v Z V →
      restrict T Z.field ∈ regularFields D T hG t → 0 ≤ t → t ≤ c →
      Real.sqrt N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512 → 0 ≤ Z.bound → 0 ≤ δ → δ < Real.log 2 →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi T)
        (Z.data.toComplex i) δ (V i)) →
      let m := Z.bound * δ
      m ≤ c → C * m ≤ 1 / 4 → (S.L : ℝ) ^ 2 * (m + m) ≤ 1 / (48 * Real.sqrt N) →
    ∀ {W : Config N S.size} {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {M : ℝ},
      EqOnBondsIn T W ((D.minimiserAt hG T Z V).gauge v) →
      (∀ x ∈ T, v x ∈ G.complexified) → 0 ≤ M →
      (∀ x ∈ T, ∀ P : Matrix (Fin N) (Fin N) ℂ, ‖Ad (v x) P‖ ≤ M * ‖P‖) →
    ∀ {f f' R₀ R₁ : ℕ} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT}
      (𝔖 : LocalisedSetting hf R₀ hf' R₁), 𝔖.X ⊆ T →
      (∀ x ∈ 𝔖.Y, 𝔖.D'.spacingAt x ≤ D.spacingAt x) →
      ∀ x ∈ 𝔖.Y, 𝔖.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W μ x‖ ≤
        M * (2 * ((S.L : ℝ) ^ 3 * t + m + 512 * N * ((S.L : ℝ) ^ 2 * (m + m)))) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_complexAxialMinimiser_near hG L
  refine ⟨c, C, hc, hC, ?_⟩
  intro S hSL hmT e R he _ D hRM T hT Z V a₀v t δ hdef hU ht htc htN hB hδ hδl hV m
    hmc hCm hm W v M hW hv hM hAd f f' R₀ R₁ hf hf' 𝔖 hX hsp x hx
  let V' := ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi T) V Z.data.toComplex
  have hrows := ComplexData.layerRows_toLayer_mem_rowPolydiscC (D := D)
    (V := V') (V' := Z.data.toComplex) hδ hδl fun i hi ↦
      GaugeGroup.IsMoveOn.piecewise (s := fun i hi ↦ S.bondsWithin i hi T) (hV i hi) hG hδ
  rw [ComplexData.toLayer_toComplex] at hrows
  have hbound := mul_le_mul_of_nonneg_left hrows.2 hB
  have hm₀ : 0 ≤ m := mul_nonneg hB hδ
  have hb := hdef.isSupportBackgroundBase
  have hr := hdef.layerRows_mem
  let P := D.complexAxialForm hG T Z.data Z.field Z.radius Z.bound (V'.toLayer D)
  let w := D.moveGauge P Z.field.toConfig
  have hw := (H hSL hmT D hRM T hT _ _ _ _ _ hb t ht htc hU _ hr m hbound hmc).1
  have hP : ∀ ν y, P ν y ∈ G.lieC := hb.complexAxialForm_mem_lieC hr
  have hsize (y) : unitNorm Z.field.toConfig P (D.spacingAt y) y ≤ m + m := by
    have hy := D.spacingAt_pos y
    have heq := (DomainSeq.spacingAt_eq_vectorBlockSpacing (D := D) y).le
    exact unitNorm_le_add hy.le hm₀ hm₀ (hb.mul_norm_complexAxialForm_le hr hbound heq)
      (fun i ↦ hb.sq_mul_norm_Dfw_complexAxialForm_le hr hbound hy.le heq i.1 i.2)
  have hlin (μ) : D.spacingAt x ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) Z.field.toConfig
      (D1 (S.spacing 0 : ℂ) Z.field.toConfig P) μ x‖ ≤ m := by
    have ha : aC D.toSeqDom = (S.spacing 0 : ℂ) := by rw [aC, D.a0_toSeqDom]
    rw [← Ds2_D1_cast D.size_eq_N0, ← ha]
    exact (pow_three_mul_norm_Ds2_D1_le_backgroundFieldNorm (D.spacingAt_pos x).le
      (DomainSeq.spacingAt_eq_vectorBlockSpacing (D := D) x).le μ).trans
        ((hb.backgroundFieldNorm_complexAxialForm_le hr).trans hbound)
  let U := expMul (S.spacing 0 : ℂ) P Z.field.toConfig
  have heq : D.minimiserAt hG T Z V = U.gauge w := by
    rw [minimiserAt, complexAxialMinimiser_eq_gauge]
    have hmove : moveC Z.field.toConfig ((S.spacing 0 : ℂ) • P) = U := by
      funext μ y
      simp only [U, moveC, expMul, Pi.smul_apply, smul_smul]
    exact congrArg (fun F : Config N S.size ↦ F.gauge w) hmove
  let v' := fun y ↦ if y ∈ T then v y else 1
  have hv' (y) : v' y ∈ G.complexified := by
    unfold v'
    split_ifs with h
    exacts [hv y h, one_mem _]
  have hW' : EqOnBondsIn T W ((U.gauge w).gauge v') := by
    intro b hb
    rw [hW b hb, heq]
    simp only [Config.gauge, v', ite_eq_left (mem_bondsIn.1 hb).1, ite_eq_left (mem_bondsIn.1 hb).2]
  have ha := 𝔖.D'.spacingAt_pos x
  rw [← le_div_iff₀' (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ (le_div_iff₀' (by positivity)).2 ?_
  have hi := innerBondsIn_mono ((𝔖.unitCube_subset x hx).trans hX)
    (DomainSeq.mem_innerBondsIn_unitCube μ)
  have hxT := hX (𝔖.Y_subset_X hx)
  have hj : current (S.spacing 0 : ℂ) hG W μ x =
      Ad (v x) (current (S.spacing 0 : ℂ) hG (U.gauge w) μ x) := by
    rw [current_congr_of_eqOnBondsIn _ _ hW' hi, current_gauge _ _ _ hv', AdF1]
    simp only [v', ite_eq_left hxT]
  rw [hj]
  have hu := (norm_current_gauge_le (S.spacing 0 : ℂ) hG U (θ := w)
    (fun y ↦ (hw y).1) μ x).trans (mul_le_mul_of_nonneg_right
      (Units.norm_mul_norm_inv_le_two (by simp) (w x) ((hw x).2.trans hCm)) (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left ((hAd x hxT _).trans
    (mul_le_mul_of_nonneg_left hu hM)) (pow_pos ha 3).le).trans ?_
  rw [mul_left_comm, mul_left_comm _ 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le (hsp x hx) 3) (norm_nonneg _)).trans
      (chainCurrentForm hGc (by omega) hU ht htN hP hsize (hlin μ) hm hi)) zero_le_two) hM

/-- The current in `lem:frame-base`(iii) at the configuration's own averages.
The field of the centre agrees with the reference field by
`IsReferenceCentre.chainBaseCentre`. The only size bound on the form is the
first one, with constant `q`. -/
theorem LocalisedSetting.exists_chainBaseCurrent_of_averages [CompactSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hGc : G.carrier ≤ G.complexified) (L : ℕ) :
    ∃ c A C : ℝ, 0 < c ∧ 1 ≤ A ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
    ∀ {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R']
      (𝔖₁ : LocalisedSetting he R he' R') {ν : FlowNumbers},
      2 * S.L ≤ R' * S.L ^ e' → 𝔖₁.D'.HasCollar 𝔖₁.Y →
    ∀ {U : SupportField G 𝔖₁.X} {Z : MinimiserCentre G S} {t q : ℝ},
      IsReferenceField 𝔖₁ hG t U → 𝔖₁.IsReferenceCentre hr hG ν U Z →
      EqOnBondsIn 𝔖₁.Y (U.extend 1).toConfig Z.field.toConfig →
      0 ≤ t → t ≤ c → 0 ≤ q → q ≤ c → A * q < Real.log 2 →
      Real.sqrt N * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512 → 0 ≤ Z.bound →
      let m := Z.bound * (A * q)
      m ≤ c → C * m ≤ 1 / 4 → (S.L : ℝ) ^ 2 * (m + m) ≤ 1 / (48 * Real.sqrt N) →
    ∀ {P : Form1 N S.size} {W : Config N S.size}
      {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      EqOnBondsIn 𝔖₁.X W (expMul (S.spacing 0 : ℂ) P (U.extend 1).toConfig) →
      (∀ d ∈ bondsIn 𝔖₁.X, P d.1 d.2 ∈ G.lieC) →
      (∀ x ∈ 𝔖₁.Y, unitNorm (U.extend 1).toConfig P (𝔖₁.D.spacingAt x) x ≤ q) →
      𝔖₁.D'.IsMinimiserAtDefined hG 𝔖₁.Y ν.a₀v Z (S.complexAverages W) →
      EqOnBondsIn 𝔖₁.Y W ((𝔖₁.D'.minimiserAt hG 𝔖₁.Y Z (S.complexAverages W)).gauge v) →
      (∀ x ∈ 𝔖₁.Y, v x ∈ G.complexified) →
      (∀ x ∈ 𝔖₁.Y, ∀ Q : Matrix (Fin N) (Fin N) ℂ, ‖Ad (v x) Q‖ ≤ 2 * ‖Q‖) →
    ∀ {f f' R₀ R₁ : ℕ} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT}
      (𝔖 : LocalisedSetting hf R₀ hf' R₁), 𝔖.X ⊆ 𝔖₁.Y →
      (∀ x ∈ 𝔖.Y, 𝔖.D'.spacingAt x ≤ 𝔖₁.D'.spacingAt x) →
      ∀ x ∈ 𝔖.Y, 𝔖.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W μ x‖ ≤
        4 * ((S.L : ℝ) ^ 3 * t + m + 512 * N * ((S.L : ℝ) ^ 2 * (m + m))) := by
  obtain ⟨c₁, C, hc₁, hC, H⟩ := DomainSeq.exists_chainBaseCurrent hG hGc L
  obtain ⟨c₂, A, hc₂, hA, F⟩ := exists_chainBaseAverages hr hG L
  refine ⟨min c₁ c₂, A, C, lt_min hc₁ hc₂, hA, hC, ?_⟩
  intro S hSL hmT e e' R R' he he' _ 𝔖₁ ν hRM hcol U Z t q hU hZ hfield ht htc hq hqc
    hlog htN hB m hmc hCm hm P W v heq hmem hsize hdef hW hv hAd f f' R₀ R₁ hf hf'
    𝔖 hX hsp x hx
  have hmove := F hSL hmT 𝔖₁ hRM hcol hU hZ ht (htc.trans (min_le_right _ _)) hq
    (hqc.trans (min_le_right _ _)) (heq.mono 𝔖₁.Y_subset_X)
    (fun d hd ↦ hmem d (bondsIn_mono 𝔖₁.Y_subset_X hd))
    fun z hz μ ↦ (mul_le_mul_of_nonneg_right (𝔖₁.spacingAt_le z) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖₁.D.spacingAt_pos z).le μ).trans (hsize z hz))
  have hreg : restrict 𝔖₁.Y Z.field ∈ regularFields 𝔖₁.D' 𝔖₁.Y hG t := by
    have hr' : restrict 𝔖₁.Y (U.extend 1) = restrict 𝔖₁.Y Z.field :=
      funext fun b ↦ eqOnBondsIn_toConfig_iff.1 hfield b.1 b.2
    rw [← hr']
    exact regularFields_subset_of_Ω_subset 𝔖₁.Ω_subset
      (SupportField.restrict_extend_mem_regularFields 𝔖₁.Y_subset_X hU.mem_regularFields 1)
  have h := H hSL hmT 𝔖₁.D' hRM hcol hdef hreg ht (htc.trans (min_le_left _ _))
    htN hB (mul_nonneg (zero_le_one.trans hA) hq) hlog hmove (hmc.trans (min_le_left _ _))
    hCm hm hW hv zero_le_two hAd 𝔖 hX hsp x hx
  rwa [← mul_assoc (2 : ℝ) 2, show (2 : ℝ) * 2 = 4 by norm_num] at h

end CoreLean.WilsonLoop

end
