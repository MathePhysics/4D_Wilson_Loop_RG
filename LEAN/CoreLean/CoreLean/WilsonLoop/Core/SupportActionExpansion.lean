module

public import CoreLean.WilsonLoop.Core.DataActionRows
public import CoreLean.WilsonLoop.Core.DataActionThird
public import CoreLean.WilsonLoop.Core.RegularDataBridge
public import CoreLean.WilsonLoop.Core.SupportInner
public import CoreLean.WilsonLoop.Core.SupportNumbers
public import CoreLean.WilsonLoop.Core.SupportedMinimalOrbit

/-!
# The least action on a support to the second order in the data of the last layer

Core (`BALABAN_CORE.tex`), `lem:data-action`(ii), (iii) and `lem:data-action-third`, for a sequence of domains which ends at the order `n` and a support `W`: if `U₀` is a minimal
configuration for the data `V` and `U'` one for the data `e^{iδ}V`, with `δ` on the bonds of the layer `n`, then
`A_W(U') - A_W(U₀) = ℓ(δ) + ½ 𝖰(δ) + O(‖δ‖_∞ ∑_b ‖δ(b)‖²)`,
with a linear function `ℓ` which is at most `C ε ∑_b ‖δ(b)‖` and the form `𝖰` of `eq:data-expansion`, which is at most `C ∑_b ‖δ(b)‖²`.

* `norm_le_of_isBigO_of_norm_le`: the coefficients of an expansion to the third order, from a bound to the second order.
* `RetainedSupportMovedMinimiserAt.norm_dataAction_smul_sub_le`: the least action is linear up to `C t² ∑_c ‖B(c)‖²` at the rows `tB`, for small `t`.
* `SupportNumbers.IsCollared`: the conditions on a sequence and a support under which the numbers `s` serve.
* `SupportNumbers.exists_action_expansion`: the expansion.
-/

@[expose] public section

open Finset Filter Asymptotics
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex RetainedVariational BlockFormDirichlet BlockFormDirichlet.LayerBump WalkLocal PairConcrete ConcretePairing PotentialOrders RetainedUnit
  _root_.CoreLean.GaugeGroup

/-! ### The coefficients of an expansion -/

/-- **The coefficients of an expansion of the third order**: if `F(t) = ta + ½t²q + O(t³)` and `F(t)` is linear up to `K t²` near `0`, then `a` is the linear coefficient and `‖q‖ ≤ 2K`. -/
theorem norm_le_of_isBigO_of_norm_le {F : ℝ → ℂ} {a a' q : ℂ} {K : ℝ} (h1 : (fun t : ℝ ↦ F t - ((t : ℂ) * a + (t : ℂ) ^ 2 / 2 * q)) =O[𝓝 0] fun t ↦ ‖t‖ ^ 3)
    (h2 : ∀ᶠ t : ℝ in 𝓝 0, ‖F t - (t : ℂ) * a'‖ ≤ t ^ 2 * K) : a = a' ∧ ‖q‖ ≤ 2 * K := by
  obtain ⟨C, hC⟩ := h1.bound
  have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖a - a' + (t : ℂ) / 2 * q‖ ≤ t * K + C * t ^ 2 := by
    filter_upwards [nhdsWithin_le_nhds hC, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with t ht1 ht2 ht
    have ht0 : 0 < t := ht
    rw [norm_pow, norm_norm, Real.norm_of_nonneg ht0.le] at ht1
    have e : (t : ℂ) * (a - a' + (t : ℂ) / 2 * q) = (F t - (t : ℂ) * a') - (F t - ((t : ℂ) * a + (t : ℂ) ^ 2 / 2 * q)) := by ring
    have h4 : t * ‖a - a' + (t : ℂ) / 2 * q‖ ≤ t * (t * K + C * t ^ 2) := by
      calc t * ‖a - a' + (t : ℂ) / 2 * q‖ = ‖(t : ℂ) * (a - a' + (t : ℂ) / 2 * q)‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
        _ ≤ t ^ 2 * K + C * t ^ 3 := by rw [e]; exact (norm_sub_le _ _).trans (add_le_add ht2 ht1)
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 ht0
  have hc : Continuous fun t : ℝ ↦ ‖a - a' + (t : ℂ) / 2 * q‖ := by fun_prop
  have hc' : Continuous fun t : ℝ ↦ t * K + C * t ^ 2 := by fun_prop
  have ha : a = a' := by
    have h5 := le_of_tendsto_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) ((hc'.tendsto 0).mono_left nhdsWithin_le_nhds) h3
    simp only [Complex.ofReal_zero, zero_div, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, norm_le_zero_iff] at h5
    exact sub_eq_zero.1 h5
  refine ⟨ha, ?_⟩
  have h6 : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖q‖ ≤ 2 * (K + C * t) := by
    filter_upwards [h3, self_mem_nhdsWithin] with t ht1 ht
    have ht0 : 0 < t := ht
    rw [ha, sub_self, zero_add, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, Complex.norm_ofNat] at ht1
    refine le_of_mul_le_mul_left ?_ ht0
    linarith only [ht1]
  have hc'' : Continuous fun t : ℝ ↦ 2 * (K + C * t) := by fun_prop
  have h7 := ge_of_tendsto ((hc''.tendsto 0).mono_left nhdsWithin_le_nhds) h6
  simpa using h7

/-- The second coefficient of an expansion of the third order is unique. -/
theorem eq_of_isBigO_of_norm_le {F : ℝ → ℂ} {a a' q q' : ℂ} {K : ℝ} (h1 : (fun t : ℝ ↦ F t - ((t : ℂ) * a + (t : ℂ) ^ 2 / 2 * q)) =O[𝓝 0] fun t ↦ ‖t‖ ^ 3)
    (h2 : ∀ᶠ t : ℝ in 𝓝 0, ‖F t - (t : ℂ) * a' - (t : ℂ) ^ 2 / 2 * q'‖ ≤ |t| ^ 3 * K) (hK : 0 ≤ K) : a = a' ∧ q = q' := by
  have h3 : ∀ η : ℝ, 0 < η → a = a' ∧ ‖q - q'‖ ≤ 2 * (η * K) := fun η hη ↦ by
    refine norm_le_of_isBigO_of_norm_le (F := fun t ↦ F t - (t : ℂ) ^ 2 / 2 * q') (h1.congr_left fun t ↦ by ring) ?_
    filter_upwards [h2, Metric.ball_mem_nhds (0 : ℝ) hη] with t ht1 ht2
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht2
    rw [show F t - (t : ℂ) ^ 2 / 2 * q' - (t : ℂ) * a' = F t - (t : ℂ) * a' - (t : ℂ) ^ 2 / 2 * q' by ring]
    refine ht1.trans ?_
    calc |t| ^ 3 * K = t ^ 2 * (|t| * K) := by rw [← sq_abs t]; ring
      _ ≤ t ^ 2 * (η * K) := by gcongr
  refine ⟨(h3 1 one_pos).1, sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η hη ↦ ?_))⟩
  have h4 : 0 < 2 * (K + 1) := by positivity
  refine ((h3 (η / (2 * (K + 1))) (by positivity)).2).trans ?_
  have h5 : η / (2 * (K + 1)) * (2 * (K + 1)) = η := div_mul_cancel₀ _ h4.ne'
  have h6 : 0 < η / (2 * (K + 1)) := by positivity
  linarith only [h5, h6]

/-! ### The least action near its base -/

section Rows

variable {N : ℕ} {S : SeqDom} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {hG : G.LieInput} {Ω : Set (Tor (ellT S.L S.mT))}
  {U : Config N (SequenceAverages.N0 S)} {V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S Ω → (Matrix (Fin N) (Fin N) ℂ)} {F : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)}
  {r δ β b' : ℝ} {W : Set (Site (SequenceAverages.N0 S))} {hΩ : S.IsWide Ω}

/-- **The number of the terms of the second order** of the least action, with `r_⋆` and `B₆` of `eq:data-action-numbers`. -/
def dataActionSecondBound (N L : ℕ) (Cd ε B₆ δ₂ : ℝ) : ℝ :=
  (262200 * B₆ ^ 2 + B₆ / (64 * dataActionRadius N L Cd ε B₆)) * (128 * summationC1 L (1 / 2) δ₂ ^ 2)

theorem dataActionSecondBound_nonneg {L : ℕ} (hL : 0 < L) {Cd ε B₆ : ℝ} (hCd : 0 < Cd) (hε : 0 < ε) (hB₆ : 0 < B₆) (δ₂ : ℝ) : 0 ≤ dataActionSecondBound N L Cd ε B₆ δ₂ := by
  have h1 := dataActionRadius_pos (N := N) hL hCd hε hB₆
  unfold dataActionSecondBound
  positivity

/-- **The least action is linear up to terms of the second order** (Core, `lem:data-action-third`, at the rows `tB` for small real `t`), with the hypotheses of `norm_dataAction_taylor_two_le`. -/
theorem _root_.CoreLean.RetainedVariational.RetainedSupportMovedMinimiserAt.norm_dataAction_smul_sub_le {a C Cd ε B₆ α : ℝ} (h : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V D F r a C)
    (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ β B₆ b') (hU : LatticeKappa.IsGField G U) (hreg : RetainedBaseFieldBounds hG W U α) (hα : 0 ≤ α)
    (hαs : Real.sqrt N * ((S.L : ℝ) ^ 2 * α) ≤ 1 / 512) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (hB₆ : 0 < B₆) (hδ : 0 < δ) (hSum : summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hR : 0 < dataActionRadius N S.L Cd ε B₆) (hr : dataActionRadius N S.L Cd ε B₆ < r) {B : LBond S → Matrix (Fin N) (Fin N) ℂ} (hB : ∀ c, B c ∈ G.lieC)
    (hB0 : ∀ c : LBond S, c.scale = 0 → B c = 0) :
    ∃ a' : ℂ, ∀ᶠ t : ℝ in 𝓝 0, ‖dataAction W U (retainedSupportMovedForm hG W Ω hΩ U V D F) ((t : ℂ) • B) - (t : ℂ) * a'‖ ≤
      t ^ 2 * (dataActionSecondBound N S.L Cd ε B₆ δ * ∑ c, ‖B c‖ ^ 2) := by
  obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, ϱ = dataActionRadius N S.L Cd ε B₆ := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = retainedSupportedComparisonSolution hG Ω U V D F := ⟨_, rfl⟩
  have hr0 : 0 < r := hR.trans hr
  have hext : ∀ z : ℂ, ‖z • B‖ < r → dataAction W U (retainedSupportMovedForm hG W Ω hΩ U V D F) (z • B) = dataAction W U φ (z • B) := fun z hz ↦ by
    obtain ⟨-, -, -, -, -, -, -, -, -, h1⟩ := h.2.2 (z • B) hz fun c ↦ (G.lieCSubmodule hG).smul_mem z (hB c)
    have h2 := (h1 fun c hc ↦ by
      rw [Pi.smul_apply, hB0 c (by
        by_contra h0
        exact hc.2 (retained_of_scale_pos S Ω (by omega) (retained_nested_wide_margin Ω hΩ) c (Nat.pos_of_ne_zero h0))), smul_zero]).1
    simp only [dataAction, h2, hφ]
  refine ⟨fderiv ℂ (dataAction W U φ) 0 B, ?_⟩
  have h1 : Tendsto (fun t : ℝ ↦ ‖(t : ℂ)‖ * ‖B‖) (𝓝 0) (𝓝 0) := (Continuous.mul Complex.continuous_ofReal.norm continuous_const).tendsto' 0 0 (by simp)
  have h2 : Tendsto (fun t : ℝ ↦ 2 * (B₆ * (‖(t : ℂ)‖ * ‖B‖))) (𝓝 0) (𝓝 0) := by simpa using (h1.const_mul B₆).const_mul 2
  filter_upwards [h1.eventually (gt_mem_nhds (half_pos hr0)), h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 1024 by norm_num))] with t ht1 ht2
  have ht3 : ‖(t : ℂ) • B‖ < r := by rw [norm_smul]; linarith only [ht1, hr0]
  have key := hφ ▸ hi.norm_dataAction_sub_fderiv_le hU hB₆ hr0 hδ hRM hSum (fun j hj ↦ (hreg j hj).1) hα hαs hB ht1.le ht2.le
  rw [hext _ ht3]
  refine key.trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, dataActionSecondBound, ← hϱ]
  have h3 : B₆ / (64 * r) ≤ B₆ / (64 * ϱ) := div_le_div_of_nonneg_left hB₆.le (by rw [hϱ]; positivity) (by rw [hϱ]; linarith only [hr])
  have h4 : 0 ≤ ∑ c, ‖B c‖ ^ 2 := sum_nonneg fun c _ ↦ sq_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
  rw [mul_assoc (262200 * B₆ ^ 2 + B₆ / (64 * ϱ))]
  exact mul_le_mul_of_nonneg_right (by linarith only [h3]) (by positivity)

end Rows

/-! ### Sequences of domains -/

section Sequence

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The rows of a field on the bonds of the layer `j` read each bond at most once. -/
theorem DomainSeq.sum_layerRows_le {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {j : ℕ} (hj : j ≤ S.k)
    (δ : Fin 4 × Site (S.cellNum j) → LieSpace hG) {g : Matrix (Fin N) (Fin N) ℂ → ℝ} (h0 : g 0 = 0) (hg : ∀ X, 0 ≤ g X) :
    ∑ c, g (D.layerRows hG j δ c) ≤ ∑ b, g (LieSpace.val (δ b)) := by
  classical
  rw [← Equiv.sum_comp D.layerBondEquiv, Fintype.sum_sigma, Finset.sum_eq_single (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (S.k + 1))]
  · refine Finset.sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn (fun _ _ ↦ Finset.mem_univ _) (fun b _ ↦ ?_) (fun _ _ _ ↦ hg _)
    change g (D.layerRows hG j δ (D.toLBond hj b.val b.property)) ≤ g (LieSpace.val (δ b.val))
    rw [DomainSeq.layerRows_apply, DomainSeq.lieRows_toLBond, Pi.single_eq_same]
  · intro k _ hne
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hscale : (D.layerBondEquiv ⟨k, b⟩).scale ≠ j := fun h ↦ hne (Fin.ext h)
    rw [DomainSeq.layerRows_apply, DomainSeq.lieRows_apply, Pi.single_eq_of_ne hscale, Pi.zero_apply, map_zero, h0]
  · simp

/-- **The sequences and supports of the numbers `s`** (Core, `def:support`, `thm:support`): the block size `M = L^e` is at least `L R₂ M₁`, the separation at least `27`, the torus longer than `10 M a_k`, and the
support is a union of cells with the collar `R₂M₁a₁` about `Ω₁`. -/
structure SupportNumbers.IsCollared {L : ℕ} (s : SupportNumbers hG L) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (W : Finset (Site S.size)) : Prop where
  L_eq : S.L = L
  m₁_le : s.m₁ ≤ e
  collar_le : S.L * s.R₂ * S.L ^ s.m₁ ≤ S.L ^ e
  le_R : 27 ≤ R
  lt_torus : 10 * S.L ^ e < S.L ^ S.mT
  isUnion : (S.grid 1 (S.one_le_mT.trans le_self_add)).IsUnion W
  isCollar : RetainedSupportWideCollar D.toSeqDom s.m₁ s.R₂ (S.toTorus W)

namespace SupportNumbers.IsCollared

variable {L : ℕ} {s : SupportNumbers hG L} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} (h : s.IsCollared D W)
  {r : ℝ} {hr : G.IsLogRadius r} {K : MinimiserConstants G r L}

include h

/-- `2L ≤ RM`. -/
theorem two_mul_L_le : 2 * S.L ≤ R * S.L ^ e := by
  have h1 : S.L ^ 1 ≤ S.L ^ e := Nat.pow_le_pow_right S.L_pos (by have := s.two_le_m₁; have := h.m₁_le; omega)
  rw [pow_one] at h1
  exact Nat.mul_le_mul (by have := h.le_R; omega) h1

/-- The collar of a support contains the blocks of the first layer. -/
theorem supportCollar : SupportCollar D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) := by
  have h1 := retained_support_test_collar D.toSeqDom s.m₁ s.R₂ h.isCollar (by have := s.collar_le_R₂; omega)
  rwa [D.ef_preimage_toTorus W] at h1

/-- **A minimal configuration at the numbers `K` is one at the numbers `s`** (Core, `thm:minimiser`(i)), as upstream's supported configuration. -/
theorem supportedMinimalField [ConnectedSpace G.carrier] (hs : s.thresholds.Holds K) {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε) (h₂ : s.B₃ * ε ≤ K.a₀v) (h₃ : ε ≤ s.aV1)
    (hV : IsRegularData hr D W V ε) {U : SupportField G W} (hU : IsMinimal hr D W hG K.a₀v V U) :
    SupportedRegularData D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) (V.toLayer D) ε ∧
      SupportedMinimalField D.toSeqDom hG (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) s.aV0 (V.toLayer D) (U.toSupported D.toSeqDom D.size_eq_N0) := by
  obtain rfl := h.L_eq
  have hmin := (supportedMinimalField_toSupported_iff hr h.two_mul_L_le h.supportCollar hG K.a₀v_pos.le K.a₀v_le_regAvgSmallConst).2 hU
  have hsub : D.Ω 1 ⊆ W := (DomainSeq.supportCollar_iff.1 h.supportCollar).Ω_one_subset
  have hεd : ε ≤ avgDomainConst N r S.L := ((le_mul_of_one_le_left hε s.one_le_B₃).trans h₂).trans (K.a₀v_le_regAvgSmallConst.trans (regAvgSmallConst_le_avgDomainConst G))
  have hreg := (isRegularData_iff_supportedRegularData_of_le_avgDomainConst hr h.two_mul_L_le hsub h.isUnion hεd).1 hV
  let T := retainedBaseReblock D.toSeqDom s.m₁ h.m₁_le (retained_base_cells h.m₁_le)
  have he : T.ef ⁻¹' S.toTorus W = Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) := D.ef_preimage_toTorus W
  have ho : RetainedSupportedMinimalOrbitAt hG T (T.ef ⁻¹' S.toTorus W) (V.toLayer D) s.aV0 (s.B₃ * ε) :=
    s.variationalProblem.core.minimalOrbitAt_reblock (S := D.toSeqDom) rfl h.m₁_le h.collar_le h.lt_torus h.isCollar (Data.toLayer_mem (D := D) _) hε h₃ (he ▸ hreg)
  rw [he] at ho
  exact ⟨hreg, (RetainedSupportedMinimalOrbitAt.supportedMinimalField_iff ho h₂ hs.a₀v_le).1 hmin⟩

end SupportNumbers.IsCollared

/-- **The action of the minimal configurations to the second order in the data of the last layer** (Core, `lem:data-action`(ii), (iii), `lem:data-action-third`; see the module documentation).  The numbers depend
on `s` and `K` only.  The field `δ` lives on the bonds with both ends in `Ω_n`, as `eq:data-expansion` asks. -/
theorem SupportNumbers.exists_action_expansion [ConnectedSpace G.carrier] {L : ℕ} (s : SupportNumbers hG L) (hL : 28 ≤ L) {r : ℝ} (hr : G.IsLogRadius r) {K : MinimiserConstants G r L}
    (hs : s.thresholds.Holds K) :
    ∃ εₛ R₀ C ϱ : ℝ, 0 < εₛ ∧ 0 < R₀ ∧ 0 ≤ C ∧
    ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)}, s.IsCollared D W → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
    ∀ {V : Data G S} {U₀ : SupportField G W} {ε : ℝ}, 0 ≤ ε → ε ≤ εₛ → IsRegularData hr D W V ε → IsMinimal hr D W hG K.a₀v V U₀ →
    ∀ {n : ℕ} (hn : n ≤ S.k), 1 ≤ n → D.Ω (n + 1) = ∅ →
    let Q : (Fin 4 × Site (S.cellNum n) → LieSpace hG) → ℂ := D.dataActionBracket hG (retainedSupportInner D.toSeqDom s.m₁ s.R₁ (S.toTorus W)) ((U₀.extend 1).toConfig.cast D.size_eq_N0)
      (current (aC D.toSeqDom) hG ((U₀.extend 1).toConfig.cast D.size_eq_N0)) n
    ∃ ℓ : (Fin 4 × Site (S.cellNum n) → LieSpace hG) →ₗ[ℝ] ℝ, (∀ δ, |ℓ δ| ≤ C * ε * ∑ b, ‖LieSpace.val (δ b)‖) ∧
      ∀ δ : Fin 4 × Site (S.cellNum n) → LieSpace hG,
        (∀ b, δ b ≠ 0 → (S.cells n hn).centre b.2 ∈ D.Ω n ∧ (S.cells n hn).centre (b.2 + unit _ b.1) ∈ D.Ω n) →
        ℓ δ = (pairForm1 (aC D.toSeqDom) (dirichletH1 (S := D.toSeqDom) hG (retainedSupportInner D.toSeqDom s.m₁ s.R₁ (S.toTorus W)) ((U₀.extend 1).toConfig.cast D.size_eq_N0)
          (current (aC D.toSeqDom) hG ((U₀.extend 1).toConfig.cast D.size_eq_N0)) (D.layerConstraint hG n δ)) (current (aC D.toSeqDom) hG ((U₀.extend 1).toConfig.cast D.size_eq_N0))).re ∧
        ‖Q δ‖ ≤ C * ∑ b, ‖LieSpace.val (δ b)‖ ^ 2 ∧
        ∀ {t : ℝ}, 0 ≤ t → t ≤ R₀ → (∀ b, ‖LieSpace.val (δ b)‖ ≤ t) →
        ∀ {V' : Data G S} {U' : SupportField G W} {ε' : ℝ}, 0 ≤ ε' → ε' ≤ εₛ → IsRegularData hr D W V' ε' → IsMinimal hr D W hG K.a₀v V' U' →
          (∀ i (hi : i ≤ S.k), i ≠ n → ∀ b ∈ D.layerBonds i hi, V' i b.1 b.2 = V i b.1 b.2) →
          (∀ b ∈ D.layerBonds n hn, (V' n b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) = expU (Complex.I • LieSpace.val (δ b)) * V n b.1 b.2) →
          |U'.action - U₀.action - ℓ δ - 1 / 2 * (Q δ).re| ≤ C * t * ∑ b, ‖LieSpace.val (δ b)‖ ^ 2 := by
  obtain ⟨Cd, εₛ, B₀, B₀', δ₂, ϱ, Ccf, hCd, hεₛ, hB₀, -, hδ₂, -, -, H⟩ := s.dataAction
  have hLp : 0 < L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hLp
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hCd0 : 0 < Cd := one_pos.trans_le hCd
  have hB := s.B₃_pos
  obtain ⟨B₆, hB₆⟩ : ∃ B₆, B₆ = max B₀ ((L : ℝ) ^ 3) := ⟨_, rfl⟩
  have hB₆0 : 0 < B₆ := hB₆ ▸ lt_max_of_lt_left hB₀
  obtain ⟨ϱ₀, hϱ₀⟩ : ∃ ϱ₀, ϱ₀ = dataActionRadius N L Cd εₛ B₆ := ⟨_, rfl⟩
  have hϱ₀0 : 0 < ϱ₀ := hϱ₀ ▸ dataActionRadius_pos hLp hCd0 hεₛ hB₆0
  have hRle : ϱ₀ ≤ dataActionRadius N L Cd εₛ B₀ := by
    have h1 : B₀ ≤ B₆ := hB₆ ▸ le_max_left _ _
    rw [hϱ₀]
    unfold dataActionRadius
    gcongr
  obtain ⟨C_G, hC_G⟩ : ∃ C, C = dataActionGradientBound L B₀ δ₂ := ⟨_, rfl⟩
  have hC_G0 : 0 ≤ C_G := hC_G ▸ zero_le_one.trans (one_le_dataActionGradientBound _ _ _)
  obtain ⟨C₂, hC₂⟩ : ∃ C, C = dataActionSecondBound N L Cd εₛ B₆ δ₂ := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := hC₂ ▸ dataActionSecondBound_nonneg hLp hCd0 hεₛ hB₆0 δ₂
  obtain ⟨C₃, hC₃⟩ : ∃ C, C = dataActionThirdBound N L Cd εₛ B₆ δ₂ := ⟨_, rfl⟩
  have hC₃0 : 0 ≤ C₃ := hC₃ ▸ dataActionThirdBound_nonneg hLp hCd0 hεₛ hB₆0 δ₂
  -- the bound of the data: `B₃ε` is below `a^v_0`, `c₆L⁻²`, and `r_⋆`
  obtain ⟨b, hb⟩ : ∃ b, b = min (K.a₀v / s.B₃) (min (1 / (512 * Real.sqrt N) * (L : ℝ)⁻¹ ^ 2 / s.B₃) (ϱ₀ / s.B₃)) := ⟨_, rfl⟩
  have hb0 : 0 < b := hb ▸ lt_min (div_pos K.a₀v_pos hB) (lt_min (by positivity) (by positivity))
  refine ⟨min (min εₛ s.aV1) b, ϱ₀ / 4, C_G * s.B₃ + 2 * C₂ + C₃, max ϱ (summationR1 L (1 / 2) δ₂), lt_min (lt_min hεₛ s.aV1_pos) hb0, by positivity, by positivity, ?_⟩
  intro S e he R _ D W h hϱ V U₀ ε hε hεs hV hU₀ n hn h1n hΩ Q
  obtain rfl := h.L_eq
  have hsmall : ∀ {x : ℝ}, x ≤ min (min εₛ s.aV1) b → x ≤ εₛ ∧ x ≤ s.aV1 ∧ s.B₃ * x ≤ K.a₀v ∧ s.B₃ * x ≤ 1 / (512 * Real.sqrt N) * (S.L : ℝ)⁻¹ ^ 2 ∧ s.B₃ * x ≤ ϱ₀ := fun {x} hx ↦ by
    obtain ⟨hx1, hx2⟩ := le_min_iff.1 hx
    rw [hb] at hx2
    obtain ⟨hx3, hx4⟩ := le_min_iff.1 hx2
    obtain ⟨hx4, hx5⟩ := le_min_iff.1 hx4
    exact ⟨hx1.trans (min_le_left _ _), hx1.trans (min_le_right _ _), (le_div_iff₀' hB).1 hx3, (le_div_iff₀' hB).1 hx4, (le_div_iff₀' hB).1 hx5⟩
  obtain ⟨hε1, hε2, hε3, hε4, hε5⟩ := hsmall hεs
  obtain ⟨hreg, hmin⟩ := h.supportedMinimalField hs hε hε3 hε2 hV hU₀
  have hα0 : 0 ≤ s.B₃ * ε := mul_nonneg hB.le hε
  have hS1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  -- the theorems on the support, for a set of fine sites equal to the preimage of the support
  have key : ∀ (W' : Set (Site (SequenceAverages.N0 D.toSeqDom))), D.toSeqDom.ef ⁻¹' S.toTorus W = W' → ∀ U₁ : SupportedConfig D.toSeqDom W' N, SupportedRegularData D.toSeqDom W' (V.toLayer D) ε →
      SupportedMinimalField D.toSeqDom hG W' s.aV0 (V.toLayer D) U₁ →
      ∃ φ : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 D.toSeqDom),
        IsDataAction hG W' (supportedConfigValue D.toSeqDom W' U₁) (V.toLayer D) s.aV0 (s.B₃ * ε) (dataActionRadius N S.L Cd εₛ B₀) C_G φ ∧
        (∀ j δ, IsDataActionDirection G (retainedSupportInner D.toSeqDom s.m₁ s.R₁ (S.toTorus W)) j δ → VanishesOnNextBlocks j δ →
          HasDataActionExpansion hG W' (retainedSupportInner D.toSeqDom s.m₁ s.R₁ (S.toTorus W)) (supportedConfigValue D.toSeqDom W' U₁) φ j δ) ∧
        ∀ B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ, (∀ c, B c ∈ G.lieC) → (∀ c : LBond D.toSeqDom, c.scale = 0 → B c = 0) →
          (∃ a' : ℂ, ∀ᶠ x : ℝ in 𝓝 0, ‖RetainedVariational.dataAction W' (supportedConfigValue D.toSeqDom W' U₁) φ ((x : ℂ) • B) - (x : ℂ) * a'‖ ≤ x ^ 2 * (C₂ * ∑ c, ‖B c‖ ^ 2)) ∧
          (‖B‖ ≤ ϱ₀ / 4 → ‖RetainedVariational.dataAction W' (supportedConfigValue D.toSeqDom W' U₁) φ B - fderiv ℂ (RetainedVariational.dataAction W' (supportedConfigValue D.toSeqDom W' U₁) φ) 0 B -
              1 / 2 * fderiv ℂ (fderiv ℂ (RetainedVariational.dataAction W' (supportedConfigValue D.toSeqDom W' U₁) φ)) 0 B B‖ ≤ C₃ * ‖B‖ * ∑ c, ‖B c‖ ^ 2) := by
    rintro _ rfl U₁ hreg' hmin'
    obtain ⟨hΩW, Do, F, r₁, hr₁, hmoved, hinner, hexp, hact⟩ := H D.toSeqDom rfl h.m₁_le h.collar_le h.le_R ((le_max_left _ _).trans hϱ) h.lt_torus (S.toTorus W) h.isCollar ε hε hε1
      (hε4.trans (by gcongr; norm_num)) (V.toLayer D) U₁ (Data.toLayer_mem (D := D) _) hreg' hmin'
    let T := retainedBaseReblock D.toSeqDom s.m₁ h.m₁_le (retained_base_cells h.m₁_le)
    have hTR : s.R₂ ≤ T.R := retained_background_reblocked_separation D.toSeqDom h.m₁_le h.collar_le
    have hR₂ : 4 * S.L ≤ s.R₂ := by have h1 := s.collar_le_R₂; have h2 : S.L * 4 ≤ S.L * (20 + 5 * s.R₁) := Nat.mul_le_mul_left _ (by omega); omega
    have hRM : 4 * T.L ≤ T.R * T.L ^ T.mM := (hR₂.trans hTR).trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
    have hsum : summationR1 T.L (1 / 2) δ₂ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
      have h1 : T.R * T.L ^ T.mM = R * S.L ^ e := retainedBaseReblock_R_mul_pow_mM _ _ _
      rw [h1]
      exact (le_max_right _ _).trans hϱ
    have hbase := (s.variationalProblem.core.minimalOrbitAt_reblock (S := D.toSeqDom) rfl h.m₁_le h.collar_le h.lt_torus h.isCollar (Data.toLayer_mem (D := D) _) hε hε2 hreg').regular_of_minimal hmin'
    have hUG := supportedConfigValue_isGField T G _ U₁ hbase.1
    have hi := hinner.mono_bound (hB₆ ▸ le_max_left B₀ ((S.L : ℝ) ^ 3))
    have hr₁' : dataActionRadius N S.L Cd εₛ B₆ < r₁ := (hϱ₀ ▸ hRle).trans_lt hr₁
    have hαs : Real.sqrt N * ((S.L : ℝ) ^ 2 * (s.B₃ * ε)) ≤ 1 / 512 := by
      calc Real.sqrt N * ((S.L : ℝ) ^ 2 * (s.B₃ * ε)) ≤ Real.sqrt N * ((S.L : ℝ) ^ 2 * (1 / (512 * Real.sqrt N) * (S.L : ℝ)⁻¹ ^ 2)) := by gcongr
        _ = 1 / 512 := by field_simp
    refine ⟨_, hC_G ▸ hact.of_reblock, fun j δ hδ hv ↦ (hexp.2 (S.toTorus W) hΩW rfl j δ hδ hv).of_reblock, fun B hBc hB0 ↦ ⟨?_, fun hBr ↦ ?_⟩⟩
    · have h1 := hmoved.norm_dataAction_smul_sub_le (S := T) hi hUG hbase.2 hα0 hαs hRM hB₆0 hδ₂ hsum (hϱ₀ ▸ hϱ₀0) hr₁' (B := B) hBc hB0
      rw [hC₂]
      exact h1
    · have h1 := hmoved.norm_dataAction_taylor_two_le (S := T) hi hUG hbase.2 hα0 (hϱ₀ ▸ hε5) hRM (hB₆ ▸ le_max_right _ _) hδ₂ hsum (hϱ₀ ▸ hϱ₀0) hr₁' (B := B) hBc (hϱ₀ ▸ hBr) hB0
      rw [hC₃]
      exact h1
  obtain ⟨φ, hφ, hexp, hbds⟩ := key _ (D.ef_preimage_toTorus W) _ hreg hmin
  have hreal := hφ.real
  rw [support_config_restrict] at hreal
  rw [SupportField.supportedConfigValue_toSupported] at hφ hexp hbds hreal
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = RetainedVariational.dataAction (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) ((U₀.extend 1).toConfig.cast D.size_eq_N0) φ := ⟨_, rfl⟩
  have hgrad := hφ.gradient 0 ⟨fun _ ↦ (G.lieCSubmodule hG).zero_mem, by rw [norm_zero]; exact hϱ₀0.le.trans hRle⟩
  rw [← hΦ] at hbds hgrad
  -- the rows of a field on the layer
  have hrC : ∀ (δ : Fin 4 × Site (S.cellNum n) → LieSpace hG) c, D.layerRows hG n δ c ∈ G.lieC := fun δ c ↦ by
    rw [DomainSeq.layerRows_apply]
    exact G.lie_subset_lieC (D.lieRows_mem_lie _ c)
  have hr0 : ∀ (δ : Fin 4 × Site (S.cellNum n) → LieSpace hG) (c : LBond D.toSeqDom), c.scale ≠ n → D.layerRows hG n δ c = 0 := fun δ c hc ↦ by
    rw [DomainSeq.layerRows_apply, DomainSeq.lieRows_apply, Pi.single_eq_of_ne hc, Pi.zero_apply, map_zero]
  have hsq : ∀ δ : Fin 4 × Site (S.cellNum n) → LieSpace hG, ∑ c, ‖D.layerRows hG n δ c‖ ^ 2 ≤ ∑ b, ‖LieSpace.val (δ b)‖ ^ 2 := fun δ ↦
    D.sum_layerRows_le hn δ (g := fun X ↦ ‖X‖ ^ 2) (by simp) fun X ↦ sq_nonneg _
  refine ⟨Complex.reCLM.toLinearMap ∘ₗ ((fderiv ℂ Φ 0).restrictScalars ℝ).toLinearMap ∘ₗ (D.layerRows hG n).toLinearMap, fun δ ↦ ?_, fun δ hδ ↦ ?_⟩
  · -- the linear part, bond by bond
    classical
    have h1 : fderiv ℂ Φ 0 (D.layerRows hG n δ) = ∑ c, fderiv ℂ Φ 0 (Pi.single c (D.layerRows hG n δ c)) := by
      rw [← map_sum, Finset.univ_sum_single]
    have h2 : ∀ c, ‖fderiv ℂ Φ 0 (Pi.single c (D.layerRows hG n δ c))‖ ≤ C_G * (s.B₃ * ε) * ‖D.layerRows hG n δ c‖ := fun c ↦ by
      by_cases hc : c.scale = n
      · have h3 := hgrad c (by omega) (Pi.single c (D.layerRows hG n δ c)) (fun d ↦ by
          by_cases hd : d = c
          · subst hd; rw [Pi.single_eq_same]; exact hrC δ d
          · rw [Pi.single_eq_of_ne hd]; exact (G.lieCSubmodule hG).zero_mem) fun d hd ↦ Pi.single_eq_of_ne hd _
        rwa [norm_zero, add_zero, Pi.single_eq_same] at h3
      · rw [hr0 δ c hc, Pi.single_zero, map_zero, norm_zero, norm_zero, mul_zero]
    have h4 := D.sum_layerRows_le hn δ (g := fun X ↦ ‖X‖) norm_zero fun X ↦ norm_nonneg _
    have h5 : 0 ≤ ∑ b, ‖LieSpace.val (δ b)‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
    calc |(fderiv ℂ Φ 0 (D.layerRows hG n δ)).re| ≤ ‖fderiv ℂ Φ 0 (D.layerRows hG n δ)‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ c, C_G * (s.B₃ * ε) * ‖D.layerRows hG n δ c‖ := by rw [h1]; exact (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ h2 c)
      _ ≤ C_G * (s.B₃ * ε) * ∑ b, ‖LieSpace.val (δ b)‖ := by rw [← mul_sum]; gcongr
      _ = (C_G * s.B₃) * ε * ∑ b, ‖LieSpace.val (δ b)‖ := by ring
      _ ≤ (C_G * s.B₃ + 2 * C₂ + C₃) * ε * ∑ b, ‖LieSpace.val (δ b)‖ := by gcongr; linarith only [hC₂0, hC₃0]
  · obtain ⟨B, hBd⟩ : ∃ B, B = D.layerRows hG n δ := ⟨_, rfl⟩
    have hBC : ∀ c, B c ∈ G.lieC := hBd ▸ hrC δ
    have hB0 : ∀ c : LBond D.toSeqDom, c.scale = 0 → B c = 0 := fun c hc ↦ hBd ▸ hr0 δ c (by omega)
    have hBs : ∑ c, ‖B c‖ ^ 2 ≤ ∑ b, ‖LieSpace.val (δ b)‖ ^ 2 := hBd ▸ hsq δ
    have hB00 : 0 ≤ ∑ c, ‖B c‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    have hd00 : 0 ≤ ∑ b, ‖LieSpace.val (δ b)‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    obtain ⟨⟨a', ha'⟩, h3⟩ := hbds B hBC hB0
    -- the expansion of `eq:data-expansion` in the direction `δ`
    have hwide := retained_support_inner_wide_of_collar D.toSeqDom s.m₁ s.R₁ s.R₂ (one_le_two.trans s.two_le_m₁) (s.twentySeven_add_le hL) _ h.isCollar
    have hdir : IsDataActionDirection (S := D.toSeqDom) G (retainedSupportInner D.toSeqDom s.m₁ s.R₁ (S.toTorus W)) n (D.layerRows hG n δ) :=
      D.isDataActionDirection_layerRows hn (fun c hc ↦ retained_of_scale_pos D.toSeqDom _ h.two_mul_L_le (retained_nested_wide_margin (S := D.toSeqDom) _ hwide) c (hc.symm ▸ h1n)) fun b hb y hy ↦
        ⟨by rcases hy with rfl | rfl; exacts [(hδ b hb).1, (hδ b hb).2], by rw [hΩ]; exact Finset.notMem_empty _⟩
    have hE := hexp n _ hdir fun c hc ↦ absurd (D.scale_le_of_Ω_succ hΩ c) (by omega)
    have hμ : (sp D.toSeqDom.L D.toSeqDom.k n)⁻¹ • D.layerRows hG n δ = D.layerConstraint hG n δ := congrArg (fun x : ℝ ↦ x⁻¹ • D.layerRows hG n δ) (S.sp_eq_spacing n)
    have hE' : ∃ a : ℂ, a = pairForm1 (aC D.toSeqDom) (dirichletH1 (S := D.toSeqDom) hG (retainedSupportInner D.toSeqDom s.m₁ s.R₁ (S.toTorus W)) ((U₀.extend 1).toConfig.cast D.size_eq_N0)
        (current (aC D.toSeqDom) hG ((U₀.extend 1).toConfig.cast D.size_eq_N0)) (D.layerConstraint hG n δ)) (current (aC D.toSeqDom) hG ((U₀.extend 1).toConfig.cast D.size_eq_N0)) ∧ (fun x : ℝ ↦ Φ ((x : ℂ) • B) - ((x : ℂ) * a + (x : ℂ) ^ 2 / 2 * Q δ)) =O[𝓝 0] fun x ↦ ‖x‖ ^ 3 := by
      refine ⟨pairForm1 (aC D.toSeqDom) (dirichletH1 (S := D.toSeqDom) hG (retainedSupportInner D.toSeqDom s.m₁ s.R₁ (S.toTorus W)) ((U₀.extend 1).toConfig.cast D.size_eq_N0)
        (current (aC D.toSeqDom) hG ((U₀.extend 1).toConfig.cast D.size_eq_N0)) (D.layerConstraint hG n δ)) (current (aC D.toSeqDom) hG ((U₀.extend 1).toConfig.cast D.size_eq_N0)),
        rfl, (order_iff_isBigO.1 hE).congr_left fun x ↦ ?_⟩
      rw [hμ, ← hΦ, ← hBd, Complex.coe_smul]
      rfl
    obtain ⟨a, haJ, hE'⟩ := hE'
    have hq := (norm_le_of_isBigO_of_norm_le hE' ha').2
    obtain ⟨ha, hQ⟩ := eq_of_isBigO_of_norm_le (F := fun x : ℝ ↦ Φ ((x : ℂ) • B)) (a' := fderiv ℂ Φ 0 B) (q' := fderiv ℂ (fderiv ℂ Φ) 0 B B) (K := C₃ * ‖B‖ * ∑ c, ‖B c‖ ^ 2) hE' (by
      have h4 : Tendsto (fun x : ℝ ↦ ‖(x : ℂ)‖ * ‖B‖) (𝓝 0) (𝓝 0) := (Continuous.mul Complex.continuous_ofReal.norm continuous_const).tendsto' 0 0 (by simp)
      filter_upwards [h4.eventually (gt_mem_nhds (show 0 < ϱ₀ / 4 by positivity))] with x hx
      have h5 := (hbds ((x : ℂ) • B) (fun c ↦ (G.lieCSubmodule hG).smul_mem _ (hBC c)) fun c hc ↦ by rw [Pi.smul_apply, hB0 c hc, smul_zero]).2 (by rw [norm_smul]; exact hx.le)
      have h6 : ∑ c, ‖((x : ℂ) • B) c‖ ^ 2 = |x| ^ 2 * ∑ c, ‖B c‖ ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun c _ ↦ by rw [Pi.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      rw [h6, norm_smul, Complex.norm_real, Real.norm_eq_abs, map_smul, map_smul, map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h5
      refine (le_of_eq (congrArg _ (by ring))).trans (h5.trans_eq (by ring))) (by positivity)
    refine ⟨?_, ?_, fun {t} ht ht' hδt {V' U' ε'} hε' hεs' hV' hU' hVi hVn ↦ ?_⟩
    · rw [← haJ, ha, hBd]
      rfl
    · calc ‖Q δ‖ ≤ 2 * (C₂ * ∑ c, ‖B c‖ ^ 2) := hq
        _ ≤ 2 * (C₂ * ∑ b, ‖LieSpace.val (δ b)‖ ^ 2) := by gcongr
        _ = (2 * C₂) * ∑ b, ‖LieSpace.val (δ b)‖ ^ 2 := by ring
        _ ≤ (C_G * s.B₃ + 2 * C₂ + C₃) * ∑ b, ‖LieSpace.val (δ b)‖ ^ 2 := by
          gcongr
          have := mul_nonneg hC_G0 hB.le
          linarith only [this, hC₃0]
    · have hBt : ‖B‖ ≤ t := (pi_norm_le_iff_of_nonneg ht).2 fun c ↦ by
        rw [hBd]
        by_cases hc : c.scale = n
        · subst hc
          rw [DomainSeq.layerRows_apply, DomainSeq.lieRows_apply, Pi.single_eq_same]
          exact hδt _
        · rw [hr0 δ c hc, norm_zero]; exact ht
      obtain ⟨hε1', hε2', hε3', -, -⟩ := hsmall hεs'
      obtain ⟨-, hmin'⟩ := h.supportedMinimalField hs hε' hε3' hε2' hV' hU'
      have hdata : V'.toLayer D = retainedBackgroundMovedData (V.toLayer D) B := by
        funext c
        obtain ⟨⟨i, b, hb⟩, rfl⟩ := D.layerBondEquiv.surjective c
        rw [retainedBackgroundMovedData, hBd, DomainSeq.layerBondEquiv_apply, Data.toLayer_toLBond, Data.toLayer_toLBond]
        by_cases hi : i.val = n
        · subst hi
          rw [DomainSeq.layerRows_apply, DomainSeq.lieRows_toLBond, Pi.single_eq_same]
          exact hVn b hb
        · rw [hr0 δ (D.toLBond _ b hb) hi, smul_zero, hVi _ _ hi b hb, expU_zero, one_mul]
      rw [hdata] at hmin'
      have h4 := (hreal B ⟨fun c ↦ hBd ▸ D.lieRows_mem_lie _ c, (hBt.trans ht').trans (by linarith only [hRle, hϱ₀0])⟩).2 _ hmin'
      rw [SupportField.supportAction_toSupported, SupportField.supportAction_toSupported, ← hΦ] at h4
      have h5 := h3 (hBt.trans ht')
      rw [h4, ← hQ] at h5
      calc |U'.action - U₀.action - (fderiv ℂ Φ 0 (D.layerRows hG n δ)).re - 1 / 2 * (Q δ).re|
          = |(((U'.action - U₀.action : ℝ) : ℂ) - fderiv ℂ Φ 0 B - 1 / 2 * Q δ).re| := by
            rw [← hBd, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
        _ ≤ C₃ * ‖B‖ * ∑ c, ‖B c‖ ^ 2 := (Complex.abs_re_le_norm _).trans h5
        _ ≤ C₃ * t * ∑ b, ‖LieSpace.val (δ b)‖ ^ 2 := by gcongr
        _ ≤ (C_G * s.B₃ + 2 * C₂ + C₃) * t * ∑ b, ‖LieSpace.val (δ b)‖ ^ 2 := by
          gcongr
          have := mul_nonneg hC_G0 hB.le
          linarith only [this, hC₂0]

end Sequence

end CoreLean.WilsonLoop

end
