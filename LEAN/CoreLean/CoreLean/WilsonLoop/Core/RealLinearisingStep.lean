module

public import CoreLean.ParamCanonical
public import CoreLean.RetainedLinearisingPairNorms
public import CoreLean.RetainedTripleSetTransposeRows
public import CoreLean.WilsonLoop.Core.RealAverages
public import CoreLean.WilsonLoop.Core.RealParameterOperators

/-!
# The linearising step of a triple is real at a regular gauge field

Core, `prop:triple-set` and `prop:parameter-field`, "real": let the configuration be a gauge field with real averages and let the operators of the triple be real. The solution `ν = D(A)` of `ν = 𝒞(A - Hν)` has values in `𝔤` if `A` has. Near `A = 0` it is the limit of the iteration from `ν = 0`, which stays in the forms with values in `𝔤`; on the whole ball `‖A‖ ≤ a₃` it follows by analytic continuation along `t ↦ D(tA)`.

* `WalkLocal.mem_of_halving`: the limit of an iteration which halves the distance to a point.
* `WalkLocal.eventually_linearisingStep_mem_lie`: reality near `0`.
* `WalkLocal.linearisingStep_mem_lie`, `WalkLocal.tripleDcan_mem_lie`: **the linearising step is real**.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete Filter Topology

/-- **The limit of a halving iteration lies in a closed set**: the iteration `y ↦ Ty` from `0` stays in the set of `P`, which lies in `K`, and it halves the distance `q(y - x)`, which controls the norm. -/
theorem mem_of_halving {X : Type*} [NormedAddCommGroup X] {K : Set X} (hK : IsClosed K) {T : X → X} {x : X} {q : X → ℝ} {C : ℝ} (hC : 0 ≤ C) (hq : ∀ y, ‖y‖ ≤ C * q y)
    {P : X → Prop} (h₀ : P 0) (hT : ∀ y, P y → P (T y) ∧ q (T y - x) ≤ 1 / 2 * q (y - x)) (hPK : ∀ y, P y → y ∈ K) : x ∈ K := by
  have h : ∀ n : ℕ, P (T^[n] 0) ∧ q (T^[n] 0 - x) ≤ (1 / 2 : ℝ) ^ n * q (0 - x) := by
    intro n
    induction n with
    | zero => exact ⟨h₀, by rw [pow_zero, one_mul]; exact le_rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(hT _ ih.1).1, (hT _ ih.1).2.trans ?_⟩
      rw [pow_succ']
      linarith only [ih.2]
  have hlim : Tendsto (fun n : ℕ ↦ C * ((1 / 2 : ℝ) ^ n * q (0 - x))) atTop (𝓝 0) := by
    have h₁ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const (q (0 - x))
    have h₂ := h₁.const_mul C
    rwa [zero_mul, mul_zero] at h₂
  have hconv : Tendsto (fun n : ℕ ↦ T^[n] 0) atTop (𝓝 x) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hq _).trans (mul_le_mul_of_nonneg_left (h n).2 hC)) hlim)
  exact hK.mem_of_tendsto hconv (Eventually.of_forall fun n ↦ hPK _ (h n).1)

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
/-- The remainder on the rows of a set vanishes at `0`. -/
theorem retainedTripleSetRemainder_zero (Z : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) :
    retainedTripleSetRemainder (S := S) Z V (0 : Form1 N (SequenceAverages.N0 S)) = 0 := by
  funext c
  change (c.val.ac : ℂ)⁻¹ • RemainderLink.Cseq S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c.val 0 = 0
  rw [RemainderLink.Cseq_zero, smul_zero]

omit [NeZero N] in
/-- The remainder on the rows of a set is of second order at `0`. -/
theorem HasRealAverages.hasStrictFDerivAt_remainder {V : Config N (SequenceAverages.N0 S)} {Z : Set (Tor (ellT S.L S.mT))} (hV : HasRealAverages (S := S) G Z V) :
    HasStrictFDerivAt (retainedTripleSetRemainder (S := S) Z V) (0 : Form1 N (SequenceAverages.N0 S) →L[ℂ] (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ)) 0 := by
  refine hasStrictFDerivAt_pi'.2 fun c ↦ ?_
  have han : AnalyticAt ℂ (fun A : Form1 N (SequenceAverages.N0 S) ↦ retainedTripleSetRemainder (S := S) Z V A c) 0 :=
    ((hV.analytic c).fun_sub ((RemainderLink.Lseq S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c.val).analyticAt 0)).fun_const_smul
      (c := (c.val.ac : ℂ)⁻¹)
  have hd : HasFDerivAt (fun A : Form1 N (SequenceAverages.N0 S) ↦ retainedTripleSetRemainder (S := S) Z V A c) ((c.val.ac : ℂ)⁻¹ • (0 : Form1 N (SequenceAverages.N0 S) →L[ℂ] Matrix (Fin N) (Fin N) ℂ)) 0 :=
    (hV.deriv c).fun_const_smul (c.val.ac : ℂ)⁻¹
  have hs := han.hasStrictFDerivAt
  have hz : (c.val.ac : ℂ)⁻¹ • (0 : Form1 N (SequenceAverages.N0 S) →L[ℂ] Matrix (Fin N) (Fin N) ℂ) = 0 := ContinuousLinearMap.ext fun v ↦ by
    change (c.val.ac : ℂ)⁻¹ • (0 : Matrix (Fin N) (Fin N) ℂ) = 0
    rw [smul_zero]
  rw [hd.fderiv.trans hz] at hs
  rw [ContinuousLinearMap.comp_zero]
  exact hs

omit [NeZero N] in
/-- The remainder on the rows of a set is real near `0`. -/
theorem HasRealAverages.eventually_setRemainder_mem_lie (hG : G.LieInput) {V : Config N (SequenceAverages.N0 S)} {Z : Set (Tor (ellT S.L S.mT))} (hV : HasRealAverages (S := S) G Z V) :
    ∀ᶠ A : Form1 N (SequenceAverages.N0 S) in 𝓝 0, (∀ μ x, A μ x ∈ G.lie) → ∀ c, retainedTripleSetRemainder (S := S) Z V A c ∈ G.lie := by
  have h : ∀ᶠ A : Form1 N (SequenceAverages.N0 S) in 𝓝 0, ∀ c : retainedTripleSetRows (S := S) Z, (∀ μ x, A μ x ∈ G.lie) →
      RemainderLink.Cseq S (fun _ ↦ True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) V c.val A ∈ G.lie :=
    eventually_all.2 fun c ↦ hV.eventually_remainder_mem_lie hG c
  refine h.mono fun A hA hreal c ↦ ?_
  have hm := G.smul_mem_lie (hA c hreal) (c.val.ac)⁻¹
  rw [Complex.ofReal_inv] at hm
  exact hm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))} {q₀ : E} {V : E → Config N (SequenceAverages.N0 S)}
  {s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} {op : E → RetainedTripleSetOperators (S := S) hG Z}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ} {D : E × retainedTripleFineSpace (S := S) hG Z → (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ)}

/-- **The linearising step is real near `0`.** -/
theorem eventually_linearisingStep_mem_lie (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D) (ha₃ : 0 < retainedLinearisingRadius S.L c₄ κ κ' B)
    (hV : HasRealAverages (S := S) G Z (V q₀)) (hop : WalkFamilies.AreTripleOpsReal (S := S) hG (op q₀)) :
    ∀ᶠ A : retainedTripleFineSpace (S := S) hG Z in 𝓝 0, (∀ μ x, A.val μ x ∈ G.lie) → ∀ c, D (q₀, A) c ∈ G.lie := by
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP
  obtain ⟨hcl, -⟩ := hFP
  have hu : Continuous fun A : retainedTripleFineSpace (S := S) hG Z ↦ landauValueNorm (S := S) (fun _ ↦ 1) (-1) A.val := by
    have h : Continuous fun A : retainedTripleFineSpace (S := S) hG Z ↦ ‖retainedLinearisingFineScale (N := N) S A.val‖ :=
      ((retainedLinearisingFineScale (N := N) S).continuous.comp continuous_subtype_val).norm
    refine h.congr fun A ↦ retainedLinearisingFineScale_norm A.val
  have hu₀ : landauValueNorm (S := S) (fun _ ↦ 1) (-1) (0 : retainedTripleFineSpace (S := S) hG Z).val = 0 := by
    rw [← retainedLinearisingFineScale_norm, ZeroMemClass.coe_zero, map_zero, norm_zero]
  obtain ⟨hD₀an, -, -, -, huni₀⟩ := hcl 0 (hu₀.le.trans ha₃.le)
  have hD₀ : D (q₀, 0) = 0 := by
    refine (huni₀ 0 (fun _ ↦ G.lie_subset_lieC G.zero_mem_lie) ((retainedTripleSetLayerNorm_le Z (fun _ ↦ 1) 0 ha₃.le).2 fun c ↦ ?_) ?_).symm
    · rw [Pi.zero_apply, norm_zero, mul_zero]
      exact ha₃.le
    · rw [map_zero, sub_zero, ZeroMemClass.coe_zero]
      exact (retainedTripleSetRemainder_zero Z (V q₀)).symm
  have hDt : Tendsto (fun A : retainedTripleFineSpace (S := S) hG Z ↦ D (q₀, A)) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun A : retainedTripleFineSpace (S := S) hG Z ↦ D (q₀, A)) 0 := hD₀an.continuousAt.comp_of_eq (f := fun A : retainedTripleFineSpace (S := S) hG Z ↦ (q₀, A)) (by fun_prop) rfl
    have h' := h.tendsto
    rwa [hD₀] at h'
  obtain ⟨M, hM₀, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ ν, ‖(op q₀).H ν‖ ≤ M * ‖ν‖ := ⟨‖LinearMap.toContinuousLinearMap (op q₀).H‖, ContinuousLinearMap.opNorm_nonneg _, (LinearMap.toContinuousLinearMap (op q₀).H).le_opNorm⟩
  obtain ⟨ε, hε₀, hε⟩ : ∃ ε : NNReal, 0 < ε ∧ (ε : ℝ) * M ≤ 1 / 2 := by
    refine ⟨⟨(2 * (M + 1))⁻¹, by positivity⟩, NNReal.coe_pos.1 (inv_pos.2 (by positivity : (0 : ℝ) < 2 * (M + 1))), ?_⟩
    change (2 * (M + 1))⁻¹ * M ≤ 1 / 2
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith only
  obtain ⟨t, ht, hLip⟩ := (hV.hasStrictFDerivAt_remainder).exists_lipschitzOnWith_of_nnNorm_lt ε (by rw [nnNorm_zero]; exact hε₀)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (hV.eventually_setRemainder_mem_lie hG))
  have hsmall : ∀ᶠ A : retainedTripleFineSpace (S := S) hG Z in 𝓝 0, ‖A‖ < ρ / 2 := by
    have h : Continuous fun A : retainedTripleFineSpace (S := S) hG Z ↦ ‖A‖ := continuous_norm
    exact h.continuousAt.eventually_lt continuousAt_const (by rw [norm_zero]; positivity)
  have hsmall' : ∀ᶠ A : retainedTripleFineSpace (S := S) hG Z in 𝓝 0, ‖D (q₀, A)‖ < ρ / (4 * (M + 1)) := by
    have h := hDt.norm
    rw [norm_zero] at h
    exact h.eventually_lt_const (by positivity)
  have hsize : ∀ᶠ A : retainedTripleFineSpace (S := S) hG Z in 𝓝 0, landauValueNorm (S := S) (fun _ ↦ 1) (-1) A.val < retainedLinearisingRadius S.L c₄ κ κ' B :=
    hu.continuousAt.eventually_lt continuousAt_const (by rw [hu₀]; exact ha₃)
  filter_upwards [hsmall, hsmall', hsize] with A hA₁ hA₂ hA₃ hreal
  obtain ⟨-, heq, -, -, -⟩ := hcl A hA₃.le
  have heq' : D (q₀, A) = retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H (D (q₀, A))).val := heq.self_of_nhds
  obtain ⟨x, hx⟩ : ∃ x, x = D (q₀, A) := ⟨_, rfl⟩
  rw [← hx] at heq' hA₂ ⊢
  have hmem : ∀ ν : retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ, ‖ν‖ ≤ 2 * ‖x‖ → (A - (op q₀).H ν).val ∈ Metric.ball (0 : Form1 N (SequenceAverages.N0 S)) ρ := fun ν hν ↦ by
    rw [mem_ball_zero_iff]
    have h₁ : ‖A - (op q₀).H ν‖ ≤ ‖A‖ + M * ‖ν‖ := (norm_sub_le _ _).trans (add_le_add le_rfl (hM ν))
    have h₂ : M * ‖ν‖ ≤ M * (2 * ‖x‖) := mul_le_mul_of_nonneg_left hν hM₀
    have h₃ : ‖x‖ * (4 * (M + 1)) < ρ := (lt_div_iff₀ (by positivity)).1 hA₂
    have h₄ : 0 ≤ ‖x‖ := norm_nonneg x
    have h₅ : ‖A - (op q₀).H ν‖ < ρ := by linarith only [h₁, h₂, h₃, h₄, hA₁]
    exact h₅
  have hK : IsClosed {ν : retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ | ∀ c, ν c ∈ G.lie} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun c ↦ hG.isClosed_lie.preimage (continuous_apply c)
  refine mem_of_halving (K := {ν : retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ | ∀ c, ν c ∈ G.lie}) hK
    (T := fun ν ↦ retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H ν).val) (x := x) (q := fun ν ↦ ‖ν‖) (C := 1) zero_le_one (fun y ↦ (one_mul ‖y‖).ge)
    (P := fun ν ↦ (∀ c, ν c ∈ G.lie) ∧ ‖ν - x‖ ≤ ‖x‖) ⟨fun _ ↦ G.zero_mem_lie, by rw [zero_sub, norm_neg]⟩ (fun ν hν ↦ ?_) (fun ν hν ↦ hν.1)
  have hν' : ‖ν‖ ≤ 2 * ‖x‖ := by
    have h : ‖ν‖ ≤ ‖ν - x‖ + ‖x‖ := by simpa only [sub_add_cancel] using norm_add_le (ν - x) x
    linarith only [h, hν.2]
  have hx' : ‖x‖ ≤ 2 * ‖x‖ := by linarith only [norm_nonneg x]
  have hstep : ‖retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H ν).val - x‖ ≤ 1 / 2 * ‖ν - x‖ := by
    have h₁ := hLip.norm_sub_le (hball (hmem ν hν')).1 (hball (hmem x hx')).1
    rw [← heq'] at h₁
    have h₂ : ‖(A - (op q₀).H ν).val - (A - (op q₀).H x).val‖ ≤ M * ‖ν - x‖ := by
      have e : (A - (op q₀).H ν).val - (A - (op q₀).H x).val = ((op q₀).H (x - ν)).val := by
        rw [map_sub]
        simp only [Submodule.coe_sub]
        abel
      rw [e, norm_sub_rev ν x]
      exact hM (x - ν)
    calc _ ≤ (ε : ℝ) * ‖(A - (op q₀).H ν).val - (A - (op q₀).H x).val‖ := h₁
      _ ≤ (ε : ℝ) * (M * ‖ν - x‖) := mul_le_mul_of_nonneg_left h₂ ε.coe_nonneg
      _ = (ε : ℝ) * M * ‖ν - x‖ := (mul_assoc _ _ _).symm
      _ ≤ 1 / 2 * ‖ν - x‖ := mul_le_mul_of_nonneg_right hε (norm_nonneg _)
  refine ⟨⟨fun c ↦ (hball (hmem ν hν')).2 (fun μ y ↦ ?_) c, hstep.trans ?_⟩, hstep⟩
  · exact (GaugeGroup.lieSubmodule hG).sub_mem (hreal μ y) (hop.H ν hν.1 μ y)
  · linarith only [hν.2, norm_nonneg (ν - x)]

/-- **The linearising step is real** on the ball `‖A‖ ≤ a₃`. -/
theorem linearisingStep_mem_lie (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D) (ha₃ : 0 < retainedLinearisingRadius S.L c₄ κ κ' B)
    (hV : HasRealAverages (S := S) G Z (V q₀)) (hop : WalkFamilies.AreTripleOpsReal (S := S) hG (op q₀)) {A : retainedTripleFineSpace (S := S) hG Z}
    (hA : landauValueNorm (S := S) (fun _ ↦ 1) (-1) A.val ≤ retainedLinearisingRadius S.L c₄ κ κ' B) (hreal : ∀ μ x, A.val μ x ∈ G.lie) (c : retainedTripleSetRows (S := S) Z) :
    D (q₀, A) c ∈ G.lie := by
  have hev := eventually_linearisingStep_mem_lie hFP ha₃ hV hop
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP
  obtain ⟨hcl, -⟩ := hFP
  refine mem_lie_of_line hG (g := fun A : retainedTripleFineSpace (S := S) hG Z ↦ D (q₀, A) c) (A := A) (fun t h₀ h₁ ↦ ?_) ?_
  · have hsize : landauValueNorm (S := S) (fun _ ↦ 1) (-1) ((t : ℂ) • A).val ≤ retainedLinearisingRadius S.L c₄ κ κ' B := by
      rw [← retainedLinearisingFineScale_norm, Submodule.coe_smul, map_smul, norm_smul, retainedLinearisingFineScale_norm, Complex.norm_real, Real.norm_of_nonneg h₀]
      have h : 0 ≤ landauValueNorm (S := S) (fun _ ↦ 1) (-1) A.val := by rw [← retainedLinearisingFineScale_norm]; exact norm_nonneg _
      exact (mul_le_of_le_one_left h h₁).trans hA
    have hD : AnalyticAt ℂ (fun B : retainedTripleFineSpace (S := S) hG Z ↦ D (q₀, B)) ((t : ℂ) • A) :=
      (hcl _ hsize).1.comp_of_eq (f := fun B : retainedTripleFineSpace (S := S) hG Z ↦ (q₀, B)) (analyticAt_const.prod analyticAt_id) rfl
    exact analyticAt_pi_iff.1 hD c
  · have hline : Tendsto (fun t : ℝ ↦ (t : ℂ) • A) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun t : ℝ ↦ (t : ℂ) • A := Complex.continuous_ofReal.smul continuous_const
      exact h.tendsto' 0 0 (by rw [Complex.ofReal_zero, zero_smul])
    exact (hline.eventually hev).mono fun t ht ↦ ht (fun μ x ↦ G.smul_mem_lie (hreal μ x) t) c

/-- **The canonical linearising step is real** on the ball `‖A‖ ≤ a₃`. -/
theorem tripleDcan_mem_lie (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D) (ha₃ : 0 < retainedLinearisingRadius S.L c₄ κ κ' B)
    (hV : HasRealAverages (S := S) G Z (V q₀)) (hop : WalkFamilies.AreTripleOpsReal (S := S) hG (op q₀)) {A : retainedTripleFineSpace (S := S) hG Z}
    (hA : landauValueNorm (S := S) (fun _ ↦ 1) (-1) A.val ≤ retainedLinearisingRadius S.L c₄ κ κ' B) (hreal : ∀ μ x, A.val μ x ∈ G.lie) (c : retainedTripleSetRows (S := S) Z) :
    tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) A c ∈ G.lie := by
  rw [tripleDcan_eq_base hFP hA]
  exact linearisingStep_mem_lie hFP ha₃ hV hop hA hreal c

end CoreLean.WalkLocal

end

end
