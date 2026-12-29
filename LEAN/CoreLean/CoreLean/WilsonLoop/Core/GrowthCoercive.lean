module

public import CoreLean.WilsonLoop.Core.GrowthData
public import CoreLean.WilsonLoop.Core.GrowthStep

/-!
# The coercive bound for a sequence and the sequence grown from it

Core (`BALABAN_CORE.tex`), `lem:stage-coercive`, for two sequences of domains `D`, `D'` of which the second grows from the first at the index `j + 1` by the set `D_j = Ω'_{j+1} ∖ Ω_{j+1}`, on a common support.
Let `U`, `U'` be the minimisers in the axial gauge for data `V`, `V'` which agree on the bonds of the common layers and satisfy `V'_{j+1} = M(V_j)` on the new bonds.  Then
`A(U) − A(U') + 𝐆(D_j, V_j) ≥ c ‖V_j(b) − M^j(U')(b)‖²` at the bonds `b` of `𝖻(D_j)`.

* `MinimiserConstants.exists_growth_coercive`: the bound.

The proof compares `U` and `U'` with the minimiser `U₀` of the sequence `D'` cut off above `j + 1`.
The step from the cut sequence is coercive (`SupportNumbers.exists_growth_step`), `A(U₀) ≥ A(U')` since `U₀` is a competitor for `U'`, and `M^j(U₀)` is closer to `M^j(U')` than half the largest value of `‖V_j − M^j(U')‖` on `𝖻(D_j)`, since `Ω_{j+2}` is far from `D_j` (`exists_growth_norm_sub_le`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A gauge-fixing function is the sum over the points at which the transports are not `id`. -/
theorem TransportRule.gaugeFixingFunction_eq_of_subset {S : Scales} (𝔱 : TransportRule G S) {j : ℕ} {hj : j + 1 ≤ S.k} {P P' : Finset (S.cells (j + 1) hj).Idx} (hP : P ⊆ P') {V V' : GField G (S.cellNum j)}
    (h : ∀ z ∈ S.offCentrePoints j hj P, 𝔱.transport j hj V' z = 𝔱.transport j hj V z) (h1 : ∀ z ∈ S.offCentrePoints j hj P', z ∉ S.offCentrePoints j hj P → 𝔱.transport j hj V' z = 1) :
    𝔱.gaugeFixingFunction j hj P' V' = 𝔱.gaugeFixingFunction j hj P V := by
  have hsub : S.offCentrePoints j hj P ⊆ S.offCentrePoints j hj P' := fun z hz ↦
    Scales.mem_offCentrePoints.2 ⟨hP (Scales.mem_offCentrePoints.1 hz).1, (Scales.mem_offCentrePoints.1 hz).2⟩
  rw [← 𝔱.gaugeFixingFunction_congr P h, TransportRule.gaugeFixingFunction, TransportRule.gaugeFixingFunction]
  refine (sum_subset hsub fun z hz hz' ↦ ?_).symm
  rw [h1 z hz hz']
  simp [ntr_one]

/-- **The coercive bound for a sequence and the sequence grown from it** (Core, `lem:stage-coercive`, for two sequences). -/
theorem MinimiserConstants.exists_growth_coercive [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) (hLo : Odd L) :
    ∃ (mMin e₀ R₀ : ℕ) (cs : ℝ), 0 < cs ∧ ∀ s : SupportNumbers hG L, mMin ≤ s.m₁ → ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → s.thresholds.Holds K →
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D D' : DomainSeq S e he R} {j : ℕ} {hj : j + 1 ≤ S.k} {p : ℕ} {Z : Finset (Site S.size)} {V V' : Data G S} {ε η' : ℝ},
      K.IsGrowthData hr hG D D' hj p Z V V' ε η' → ((S.L : ℝ) ^ 3) ^ (p - j) * ε ≤ c → η' ≤ c → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → s.IsCollared (D.truncate j) Z →
    ∀ b ∈ D.layerBonds j (by omega), b ∈ S.bondsMeeting j (by omega) (D'.Ω (j + 1)) →
      cs * ‖(((V j b.1 b.2 : G.carrier) : GLN) : Mat) - ((fieldAverage S hr j (by omega) ((K.minimiser hr hG D' Z V').extend V'.background) b.1 b.2 : G.carrier) : GLN)‖ ^ 2 ≤
        (K.minimiser hr hG D Z V).action - (K.minimiser hr hG D' Z V').action + (TransportRule.mean S hr hG).gaugeFixingFunction j hj ((S.cells (j + 1) hj).pointsIn (D'.Ω (j + 1) \ D.Ω (j + 1))) (V j) := by
  obtain ⟨mMin, c₁, hc₁, Hs⟩ := SupportNumbers.exists_growth_step (N := N) hr hG hL hLo
  obtain ⟨e₀, R₀, Hn⟩ := exists_growth_norm_sub_le (N := N) hr hG L
  obtain ⟨ϱ₁, Hn⟩ := Hn (1 / 2) (by norm_num)
  obtain ⟨c₃, hc₃, Hb⟩ := DomainSeq.IsGrowthTriple.exists_norm_mul_inv_sub_one_le hr hG L
  refine ⟨mMin, e₀, R₀, c₁ / 4, by positivity, fun s hs K hK he₀ hR₀ hKs ↦ ?_⟩
  obtain ⟨t, ϱ₂, ht, Hs⟩ := Hs s hs hKs
  obtain ⟨c₂, hc₂, Hn⟩ := Hn K hK he₀ hR₀
  have hLp : 0 < L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hLp
  have hB := K.B₃_pos
  have ha := K.a₁v_pos
  have ha₀ := K.a₀v_pos
  have hrc := regAvgSmallConst_pos (N := N) G hr.pos hLp
  -- the numbers: every constant below is at most `Q`, and every bound at least `m`
  obtain ⟨A, hA⟩ : ∃ A, A = (L : ℝ) ^ 3 * K.B₃ + K.B₃ * (2 * ((L : ℝ) ^ 2 * (L ^ 3 * K.B₃))) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 1 + A + 2 * ((L : ℝ) ^ 2 * (L ^ 3 * K.B₃)) + (4 + 2800 * Real.sqrt N * L ^ 2 * A) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = min (min (min K.a₁v K.a₀v) (regAvgSmallConst G r L)) (min t (min c₂ c₃)) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hQ1 : 0 < 2800 * Real.sqrt N * L ^ 2 * A ∨ 0 ≤ 2800 * Real.sqrt N * L ^ 2 * A := Or.inr (by positivity)
  have hQ0 : 0 < Q := by rw [hQ]; positivity
  have hm0 : 0 < m := by rw [hm]; positivity
  refine ⟨m / Q, max ϱ₁ ϱ₂, by positivity, fun {S e he R _ D D' j hj p Z V V' ε η'} h hε hη hϱ hcol b hb hbΩ ↦ ?_⟩
  obtain rfl := h.fits.L_eq
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hε0 := h.ε_nonneg
  have hεc : ε ≤ m / Q := (le_mul_of_one_le_left hε0 (one_le_pow₀ (one_le_pow₀ hL1))).trans hε
  have hscale : ∀ {a x : ℝ}, 0 ≤ a → a ≤ Q → x ≤ m / Q → a * x ≤ m := fun {a x} ha haQ hx ↦
    (mul_le_mul_of_nonneg_left hx ha).trans (by rw [mul_div_assoc', div_le_iff₀ hQ0, mul_comm]; exact mul_le_mul_of_nonneg_left haQ hm0.le)
  have hX0 : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * (S.L ^ 3 * K.B₃)) := by positivity
  have hY0 : 0 ≤ 2800 * Real.sqrt N * S.L ^ 2 * A := by positivity
  have hma₁ : m ≤ K.a₁v := by rw [hm]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hma₀ : m ≤ K.a₀v := by rw [hm]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmr : m ≤ regAvgSmallConst G r S.L := by rw [hm]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hmt : m ≤ t := by rw [hm]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hm₂ : m ≤ c₂ := by rw [hm]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm₃ : m ≤ c₃ := by rw [hm]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεm : ε ≤ m := by simpa using hscale zero_le_one (by rw [hQ]; linarith) hεc
  have hηm : η' ≤ m := by simpa using hscale zero_le_one (by rw [hQ]; linarith) hη
  have hε₂m : 2 * ((S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε))) ≤ m := (hscale hX0 (by rw [hQ]; linarith) hεc).trans_eq' (by ring)
  have hBε : 0 ≤ K.B₃ * ε := mul_nonneg hB.le hε0
  have hε₂0 : 0 ≤ (S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε)) := by positivity
  have hrg : (S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε)) ≤ regAvgSmallConst G r S.L := by linarith
  have hαm : A * ε ≤ m := hscale hA0.le (by rw [hQ]; linarith) hεc
  have hbd : 4 * η' + 2800 * Real.sqrt N * S.L ^ 2 * (A * ε) ≤ m := by
    have h1 := hscale (a := 4 + 2800 * Real.sqrt N * S.L ^ 2 * A) (x := max η' ε) (by positivity) (by rw [hQ]; linarith) (max_le hη hεc)
    have h2 := mul_le_mul_of_nonneg_left (le_max_right η' ε) hY0
    have h3 := le_max_left η' ε
    nlinarith only [h1, h2, h3]
  have hA₁ : (S.L : ℝ) ^ 3 * (K.B₃ * ε) ≤ A * ε := by
    have : 0 ≤ K.B₃ * (2 * ((S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε)))) := by positivity
    rw [hA]; linarith
  have hA₂ : K.B₃ * (2 * ((S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε)))) ≤ A * ε := by
    have : 0 ≤ (S.L : ℝ) ^ 3 * (K.B₃ * ε) := by positivity
    rw [hA]; linarith
  have htop : ((S.L : ℝ) ^ 3) ^ (p - (j + 1)) * (K.B₃ * (2 * ((S.L : ℝ) ^ 2 * (S.L ^ 3 * (K.B₃ * ε))))) ≤ K.a₀v := by
    have h1 : 0 ≤ (S.L : ℝ) ^ 3 * K.B₃ := by positivity
    have h2 := hscale (a := K.B₃ * (2 * ((S.L : ℝ) ^ 2 * K.B₃))) (by positivity) (by
      have : K.B₃ * (2 * ((S.L : ℝ) ^ 2 * K.B₃)) ≤ K.B₃ * (2 * ((S.L : ℝ) ^ 2 * (S.L ^ 3 * K.B₃))) := by gcongr; exact le_mul_of_one_le_left hB.le (one_le_pow₀ hL1)
      rw [hQ, hA] at *; linarith) hε
    refine le_trans (le_of_eq ?_) (h2.trans hma₀)
    obtain ⟨q, hq⟩ : ∃ q, p = j + 1 + q := ⟨p - (j + 1), by have := h.le_top; omega⟩
    rw [show p - (j + 1) = q by omega, show p - j = q + 1 by omega, pow_succ]
    ring
  -- the three fields
  have hT := h.isGrowthTriple hK (hεm.trans hma₁) hrg (hε₂m.trans hma₁) hA₁ hA₂
  have hT1 : (D'.truncate (j + 1)).Ω 1 ⊆ D.Ω 1 := (D'.truncate_Ω_subset _ 1).trans h.Ω_one_eq.subset
  have hTj1 : ((D'.truncate (j + 1)).truncate j).Ω 1 ⊆ D.Ω 1 := ((D'.truncate (j + 1)).truncate_Ω_subset _ 1).trans hT1
  have hTj : (D'.truncate (j + 1)).truncate j = D.truncate j := ((D'.isGrowthAt_truncate_succ j).truncate_eq.trans ((D'.truncate j).truncate_eq_self_of_Ω_succ_eq_empty (DomainSeq.truncate_Ω_of_lt (Nat.lt_succ_self j)))).trans h.growth.truncate_eq
  have hV₀ := h.isRegularData_averages hK (hεm.trans hma₁) hrg (D'.truncate_Ω_subset (j + 1))
  have hV₀' := h.isRegularData_averages hK (hεm.trans hma₁) hrg (D₁ := (D'.truncate (j + 1)).truncate j) fun i ↦ ((D'.truncate (j + 1)).truncate_Ω_subset _ i).trans (D'.truncate_Ω_subset _ i)
  have H₀ := h.minimiserHyp hK hT1
  have hstep := Hs hT rfl (hαm.trans hmt) (hηm.trans hmt) ((le_max_right _ _).trans hϱ) (hTj ▸ hcol) H₀.minimalOrbit (h.minimiserHyp hK hTj1).minimalOrbit
    (hV₀.mono (hε₂m.trans hmt)) (H₀.isMinimal_axialMinimiser _ (hV₀.mono (hε₂m.trans hma₁))) (hV₀'.mono (hε₂m.trans hmt)) (h.isMinimal_truncate hK (hεm.trans hma₁) hrg (hε₂m.trans hma₁))
    fun b hb ↦ (h.average_eq_averages hTj1 1 _ h.one_le hb).symm
  -- the largest value `β` of `‖V_j − M^j(U')‖` on `𝖻(D_j)`
  obtain ⟨f, hf⟩ : ∃ f : Fin 4 × Site (S.cellNum j) → ℝ, f = fun b ↦ ‖(((V j b.1 b.2 : G.carrier) : GLN) : Mat) - ((fieldAverage S hr j (by omega) ((K.minimiser hr hG D' Z V').extend V'.background) b.1 b.2 : G.carrier) : GLN)‖ := ⟨_, rfl⟩
  have hf0 : ∀ b, 0 ≤ f b := fun b ↦ by rw [hf]; exact norm_nonneg _
  obtain ⟨b₀, hb₀, hmax⟩ := exists_max_image ((D.layerBonds j (by omega)).filter (· ∈ S.bondsMeeting j (by omega) (D'.Ω (j + 1)))) f ⟨b, mem_filter.2 ⟨hb, hbΩ⟩⟩
  obtain ⟨hb₀D, hb₀Ω⟩ := mem_filter.1 hb₀
  have hbmax := hmax b (mem_filter.2 ⟨hb, hbΩ⟩)
  have hUD := ((h.minimiserHyp hK (D₁ := D) subset_rfl).axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG) hε0 (hεm.trans hma₁) h.regular).2
  have hU'D := ((h.minimiserHyp hK (D₁ := D') h.Ω_one_eq.subset).axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG) hε0 (hεm.trans hma₁) h.regular').2
  have hU₀D := (H₀.axialMinimiser_mem_constraintSet (TransportRule.mean S hr hG) (by positivity) (hε₂m.trans hma₁) hV₀).2
  have hUg := (h.mem_growth hK (hεm.trans hma₁)).2
  have hcell : S.bondCells (by omega) b₀ ⊆ Z := h.bondCells_subset subset_rfl (by omega) h.one_le (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb₀D).1)
  have hVU : supportAverage S hr j (by omega) (K.minimiser hr hG D Z V) b₀.1 b₀.2 = V j b₀.1 b₀.2 := h.average_eq_data subset_rfl hUD 1 _ h.one_le hb₀D
  have hβ : f b₀ ≤ c₂ := by
    have h1 := ((Hb hT rfl (hαm.trans hm₃)).2 b₀ hb₀D hb₀Ω).trans (hbd.trans hm₂)
    rw [Subgroup.coe_mul, Subgroup.coe_inv, norm_mul_inv_sub_one'' (G.unitary _ (Subtype.prop _)), hVU] at h1
    rw [hf]
    refine le_of_eq_of_le ?_ h1
    beta_reduce
    rw [fieldAverage_extend_eq_of_subset hr _ V'.background 1 (by omega) hcell]
  obtain ⟨k₁, W, hW⟩ := h.support
  have hW' : (W.ofΩOneSubset h.Ω_one_eq.subset : D'.Support K.eM₁ k₁ K.R₂).sites = W.sites := rfl
  have hclose := Hn hj h.one_le h.growth h.fits h.fits' (by exact_mod_cast (le_max_left _ _).trans hϱ) W _ hW' (V := V) (V' := V') (V₀ := K.minimiserAverages hr hG D Z V)
    (hW ▸ h.regular.mono (hεm.trans hm₂)) (hW ▸ h.regular'.mono (hεm.trans hm₂)) (hW ▸ hV₀.mono (hε₂m.trans hm₂)) rfl rfl rfl (hf0 b₀) hβ
  subst hW
  have hclose := hclose
    (fun i hi hij x hx hx₁ hx₂ ↦ by
      have hx' : x ∈ D'.layerBonds i hi := by
        by_cases h' : i = j + 1
        · subst h'; exact h.growth.layerBonds_succ_subset hi hx
        · rw [h.growth.layerBonds_eq hi hij h']; exact hx
      rw [hUD i hi x hx hx₁ hx₂, hU'D i hi x hx' hx₁ hx₂, h.eq_data i hi x hx hx' hx₁ hx₂])
    (fun x hx hx₁ hx₂ ↦ by
      rw [hUD j (by omega) x hx hx₁ hx₂]
      by_cases hxΩ : x ∈ S.bondsMeeting j (by omega) (D'.Ω (j + 1))
      · have := hmax x (mem_filter.2 ⟨hx, hxΩ⟩)
        rw [hf] at this ⊢
        exact this
      · have hx' : x ∈ D'.layerBonds j (by omega) := by
          rw [Scales.mem_bondsMeeting, not_or] at hxΩ
          exact D'.mem_layerBonds.2 ⟨by rw [h.growth.Ω_eq_of_ne j (by omega)]; exact (D.mem_layerBonds.1 hx).1, hxΩ⟩
        rw [hU'D j (by omega) x hx' hx₁ hx₂, h.eq_data j (by omega) x hx hx' hx₁ hx₂, sub_self, norm_zero]
        exact hf0 b₀)
    (fun x hx hx₁ hx₂ ↦ by
      rw [hU'D (j + 1) hj x hx hx₁ hx₂, ← hUg (j + 1) hj x hx hx₁ hx₂]
      exact h.fieldAverage_extend_eq h.Ω_one_eq.subset _ _ hj (by omega) hx)
    (fun i hi hij x hx hx₁ hx₂ ↦ by
      have hx' : x ∈ D'.layerBonds i hi := by rwa [D'.truncate_layerBonds_of_lt (by omega)] at hx
      rw [hU₀D i hi x hx hx₁ hx₂, hU'D i hi x hx' hx₁ hx₂, ← hUg i hi x hx' hx₁ hx₂, K.minimiserAverages_apply hr hG D W.sites V hi]
      exact fieldAverage_extend_eq_of_subset hr _ _ _ hi ((h.minimiserHyp hK (D₁ := D') h.Ω_one_eq.subset).containsLayerBlocks i hi x hx' hx₁ hx₂))
    (fun x hx hx₁ hx₂ ↦ by rw [hU₀D (j + 1) hj x hx hx₁ hx₂, K.minimiserAverages_apply hr hG D W.sites V hj])
    b₀ (D'.bondCells_subset_of_mem_bondsMeeting_succ (by have := H₀.two_mul_L_le; have := S.L_pos; omega) h.one_le hj hb₀Ω)
  -- the gauge fixing
  have hg : (TransportRule.mean S hr hG).gaugeFixingFunction j hj ((S.cells (j + 1) hj).pointsIn (D'.Ω (j + 1))) (supportAverage S hr j (by omega) (K.minimiser hr hG D W.sites V)) =
      (TransportRule.mean S hr hG).gaugeFixingFunction j hj ((S.cells (j + 1) hj).pointsIn (D'.Ω (j + 1) \ D.Ω (j + 1))) (V j) := by
    refine TransportRule.gaugeFixingFunction_eq_of_subset _ (fun y hy ↦ CubeGrid.mem_pointsIn.2 (mem_sdiff.1 (CubeGrid.mem_pointsIn.1 hy)).1) (fun z hz ↦ ?_) fun z hz hz' ↦ ?_
    · have hy := mem_sdiff.1 (CubeGrid.mem_pointsIn.1 (Scales.mem_offCentrePoints.1 hz).1)
      exact h.transport_eq_data hK (hεm.trans hma₁) (mem_sdiff.2 ⟨(D'.centre_mem_iff_centre_parent hj z).2 hy.1, fun h' ↦ hy.2 ((D.centre_mem_iff_centre_parent hj z).1 h')⟩)
    · have hy := CubeGrid.mem_pointsIn.1 (Scales.mem_offCentrePoints.1 hz).1
      refine hT.transport z ((D.centre_mem_iff_centre_parent hj z).2 ?_)
      by_contra h'
      exact hz' (Scales.mem_offCentrePoints.2 ⟨CubeGrid.mem_pointsIn.2 (mem_sdiff.2 ⟨hy, h'⟩), (Scales.mem_offCentrePoints.1 hz).2⟩)
  have hs := hstep b₀ hb₀Ω
  rw [hg, hVU] at hs
  have hact := h.action_le hK (hεm.trans hma₁) (by positivity) (hε₂m.trans hma₁) hV₀ htop
  -- `β ≤ 2 ‖M^j(U) − M^j(U₀)‖`
  rw [fieldAverage_extend_eq_of_subset hr (K.minimiser hr hG (D'.truncate (j + 1)) W.sites (K.minimiserAverages hr hG D W.sites V)) _ 1 (by omega) hcell] at hclose
  obtain ⟨x, hx⟩ : ∃ x, x = ‖(((V j b₀.1 b₀.2 : G.carrier) : GLN) : Mat) - ((supportAverage S hr j (by omega) (K.minimiser hr hG (D'.truncate (j + 1)) W.sites (K.minimiserAverages hr hG D W.sites V)) b₀.1 b₀.2 : G.carrier) : GLN)‖ := ⟨_, rfl⟩
  have htri : f b₀ ≤ x + 1 / 2 * f b₀ := by
    refine le_trans ?_ (add_le_add_right hclose x)
    rw [hf, hx]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [← hx] at hs
  have hsq : f b ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (hf0 b) (hbmax.trans (by linarith)) 2
  have hfin : c₁ / 4 * f b ^ 2 ≤ c₁ * x ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ c₁ / 4)
    linarith
  rw [hf] at hfin
  exact hfin.trans (hs.trans (by linarith))

end CoreLean.WilsonLoop

end
