module

public import CoreLean.ULPF
public import CoreLean.AnalyticIntegral
public import CoreLean.KindSeminorm
public import CoreLean.DataKindBlockNorm
public import CoreLean.ParamFieldA

@[expose] public section

/-!
# Walk families under an integral

`lem:square-root-walks` and `lem:logarithm-walks` integrate families of walk terms of data over a parameter `x`:
`𝒦_λ = ∫ℛ_λ(x) dν(x)`. `isWalkFamily_integral`: if `(ℛ_λ(x))_λ` is, for almost every `x`, a family of walk terms on
`𝔔` from data to data with the constants `(B(x), p, δ)`, the walks independent of `x`, the numbers `b_λ(x)` and `B`
integrable, and the terms measurable in `x`, then `(∫ℛ_λ(x) dν)_λ` is a family with the constants `(∫B dν, p, δ)` and
the numbers `∫b_λ(x) dν`:
* (W1) by integrating the bound (`‖(∫ℛ f)(c)‖ ≤ ∫‖ℛ(x)f(c)‖`, the block norm being a supremum over the bonds);
* (W2) the locality and the covariance pass to the integral (the gauge action is continuous linear); the holomorphy is
  `AnalyticIntegral.analyticAt_integral` on the space `E₀ = φ(W)` of finite dimension of the directions: the terms are
  analytic on a ball of `E₀` on which the quadruples stay admissible (the local domains are open), bounded there by
  `M b_λ(x)` (`dataKind_norm_le`);
* (W3) `Σ_λ ∫b_λ = ∫Σ_λ b_λ ≤ ∫B`.
-/

open Filter Topology Metric MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity SmallFieldBlocks SFBounds

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
  {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

/-- **The norms of the terms of a family of data**: `‖𝒦_ι(Φ)‖ ≤ Mb_ι` at the admissible quadruples, with `M`
independent of the quadruple (the block norms of data do not depend on the configuration). -/
lemma dataKind_norm_le (hRM : S.L ≤ S.R * S.L ^ S.mM) (p : ℤ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {B δ : ℝ} {b : I → ℝ} {K : I → Quad S N → Dat},
      IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K → 0 ≤ δ →
      ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ‖K ι Φ‖ ≤ M * b ι := by
  have hκ := dataKind_isBlockNorm (N := N) S hRM
  obtain ⟨C, hC⟩ := hκ.dominates (fun _ _ => 1)
  refine ⟨max C 0 * (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) * (Fintype.card (Bp S) : ℝ),
    mul_nonneg (mul_nonneg (le_max_right _ _) (Finset.sum_nonneg fun y _ =>
      zpow_nonneg (vectorBlockSpacing_pos S y.1).le _)) (Nat.cast_nonneg _), ?_⟩
  intro B δ b K hK hδ ι Φ hΦ
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _)
    (Finset.sum_nonneg fun y _ => zpow_nonneg (vectorBlockSpacing_pos S y.1).le _)) (Nat.cast_nonneg _))
    (hK.b_nonneg ι)) fun f => ?_
  have h1 := term_norm_le hK hκ hκ hδ Φ ι hΦ f (C := C) hC
  have h2 : ∀ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y' ≤ ‖f‖ := fun y' =>
    dataKind_blk_le S Φ.U f y' (fun c _ => norm_le_pi_norm f c) (norm_nonneg _)
  have h3 : ∑ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y' ≤ (Fintype.card (Bp S) : ℝ) * ‖f‖ := by
    calc _ ≤ ∑ _y' : Bp S, ‖f‖ := Finset.sum_le_sum fun y' _ => h2 y'
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h4 : ∑ y : Bp S, vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y' ≤
      (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) * ((Fintype.card (Bp S) : ℝ) * ‖f‖) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left h3 (zpow_nonneg (vectorBlockSpacing_pos S y.1).le _)
  refine h1.trans ?_
  have hb := hK.b_nonneg ι
  calc max C 0 * (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y') * b ι
      ≤ max C 0 * ((∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) * ((Fintype.card (Bp S) : ℝ) * ‖f‖)) * b ι :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (le_max_right _ _)) hb
    _ = _ := by ring

/-- **A family of walk terms of data integrated over a parameter** (see the module documentation). -/
theorem isWalkFamily_integral (hRM : S.L ≤ S.R * S.L ^ S.mM) (hloc : IsLocalDomains G 𝔔) (hδ : 0 ≤ δ)
    {ν : Measure ℝ} {Bx : ℝ → ℝ} {bb : ℝ → I → ℝ} {R : ℝ → I → Quad S N → Dat}
    (hR : ∀ᵐ x ∂ν, IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (Bx x) p δ ω (bb x) (R x))
    (hmeas : ∀ ι Φ, AEStronglyMeasurable (fun x => R x ι Φ) ν)
    (hbint : ∀ ι, Integrable (fun x => bb x ι) ν) (hBint : Integrable Bx ν) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (∫ x, Bx x ∂ν) p δ ω (fun ι => ∫ x, bb x ι ∂ν)
      (fun ι Φ => ∫ x, R x ι Φ ∂ν) := by
  classical
  obtain ⟨M, hM0, hMb⟩ := dataKind_norm_le (G := G) (𝔔 := 𝔔) (ω := ω) hRM p
  have hint : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → Integrable (fun x => R x ι Φ) ν := fun ι Φ hΦ =>
    ((hbint ι).const_mul M).mono' (hmeas ι Φ) (by filter_upwards [hR] with x hx; exact hMb hx hδ ι Φ hΦ)
  have hintf : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ f, Integrable (fun x => R x ι Φ f) ν :=
    fun ι Φ hΦ f => (ContinuousLinearMap.apply ℂ (LBond S → Mat) f).integrable_comp (hint ι Φ hΦ)
  have happ : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ f, (∫ x, R x ι Φ ∂ν) f = ∫ x, R x ι Φ f ∂ν :=
    fun ι Φ hΦ f => ContinuousLinearMap.integral_apply (hint ι Φ hΦ) f
  have hcoord : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ f c, (∫ x, R x ι Φ ∂ν) f c = ∫ x, R x ι Φ f c ∂ν :=
    fun ι Φ hΦ f c => by
      rw [happ ι Φ hΦ f]
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) c).integral_comp_comm
        (hintf ι Φ hΦ f)).symm
  -- the block norm of the integral
  have hblk : ∀ ι Φ, Admissible hD RW 𝔔 (ω ι).X Φ → ∀ f (y : Bp S) {F : ℝ → ℝ}, Integrable F ν →
      (∀ᵐ x ∂ν, (dataKind (N := N) S).blk Φ.U (R x ι Φ f) y ≤ F x) →
      (dataKind (N := N) S).blk Φ.U ((∫ x, R x ι Φ ∂ν) f) y ≤ ∫ x, F x ∂ν := by
    intro ι Φ hΦ f y F hF hle
    have hF0 : 0 ≤ ∫ x, F x ∂ν := integral_nonneg_of_ae (by
      filter_upwards [hle] with x hx; exact (dataKind_blk_nonneg S _ _ _).trans hx)
    refine dataKind_blk_le S _ _ y (fun c hc => ?_) hF0
    rw [hcoord ι Φ hΦ f c]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hF ?_)
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) c).integrable_comp
        (hintf ι Φ hΦ f)).norm
    · filter_upwards [hle] with x hx
      exact (le_dataKind_blk S Φ.U _ hc).trans hx
  refine
    { b_nonneg := fun ι => integral_nonneg_of_ae (by filter_upwards [hR] with x hx; exact hx.b_nonneg ι)
      reads_last := fun ι Φ hΦ f => ?_
      vanishes_first := fun ι Φ hΦ f y hy => ?_
      bound := fun ι Φ hΦ f y hy => ?_
      local_quad := fun ι Φ Φ' h => ?_
      holo := fun ι U v {W} _ _ φ hLie hadm => ?_
      covariant := fun ι Φ u hu hΦ hΦ' f => ?_
      majorant := fun q r s hs => ?_ }
  · -- reads the input on the last cube
    rw [happ ι Φ hΦ, happ ι Φ hΦ]
    exact integral_congr_ae (by filter_upwards [hR] with x hx; exact hx.reads_last ι Φ hΦ f)
  · -- vanishes off the first cube
    refine le_antisymm ?_ (dataKind_blk_nonneg S _ _ _)
    have h := hblk ι Φ hΦ f y (F := fun _ => 0) (integrable_zero _ _ _) (by
      filter_upwards [hR] with x hx; exact (hx.vanishes_first ι Φ hΦ f y hy).le)
    simpa using h
  · -- the bound
    set Cf := WalkLocal.vectorBlockSpacing S y.1 ^ p *
      ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
        Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * (dataKind (N := N) S).blk Φ.U f y' with hCf
    have h := hblk ι Φ hΦ f y (F := fun x => bb x ι * Cf) ((hbint ι).mul_const Cf) (by
      filter_upwards [hR] with x hx
      have := hx.bound ι Φ hΦ f y hy
      rw [hCf, ← mul_assoc]; exact this)
    rw [integral_mul_const] at h
    rw [mul_assoc]
    convert h using 3
  · -- locality in the quadruple
    exact integral_congr_ae (by filter_upwards [hR] with x hx; exact hx.local_quad ι Φ Φ' h)
  · -- holomorphy, on the space of finite dimension of the directions
    let E0 := LinearMap.range (φ : W →ₗ[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    let ι0 := E0.subtypeL
    let φ0 : W →L[ℂ] E0 := φ.codRestrict E0 fun w => ⟨w, rfl⟩
    have hLie0 : ∀ e : E0, LieCQuad G (v + ι0 e) := fun e => by
      obtain ⟨w, hw⟩ := e.2
      have : ι0 e = φ w := hw.symm
      rw [this]; exact hLie w
    have hadm0 : Admissible hD RW 𝔔 (ω ι).X (Quad.move U (v + ι0 0)) := by simpa using hadm
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (admissible_eventually_move hloc U v ι0 hLie0 hadm0)
    have hF : AnalyticAt ℂ (fun e : E0 => ∫ x, R x ι (Quad.move U (v + ι0 e)) ∂ν) 0 := by
      refine AnalyticIntegral.analyticAt_integral (E := E0) (M := fun x => M * bb x ι) hρ ?_ ?_
        ((hbint ι).const_mul M) fun e _ => hmeas ι _
      · filter_upwards [hR] with x hx
        intro e he
        refine analyticAt_of_shift ?_
        have hL : ∀ e' : E0, LieCQuad G ((v + ι0 e) + ι0 e') := fun e' => by
          rw [add_assoc, ← map_add]; exact hLie0 (e + e')
        have h := hx.holo ι U (v + ι0 e) (W := E0) ι0 hL (hball e he)
        refine h.congr (Eventually.of_forall fun e' => ?_)
        simp only [map_add, add_assoc]
      · filter_upwards [hR] with x hx
        intro e he
        exact hMb hx hδ ι _ (hball e he)
    have hcomp : (fun w : W => ∫ x, R x ι (Quad.move U (v + φ w)) ∂ν) =
        (fun e : E0 => ∫ x, R x ι (Quad.move U (v + ι0 e)) ∂ν) ∘ φ0 := by
      funext w; rfl
    rw [hcomp]
    exact hF.comp_of_eq (φ0.analyticAt 0) (map_zero φ0)
  · -- covariance
    obtain ⟨T, hT⟩ := (dataKind_isSeminormKind (N := N) (S := S)).act_clm u
    rw [happ ι _ hΦ', happ ι Φ hΦ]
    simp only [hT]
    rw [← T.integral_comp_comm (hintf ι Φ hΦ f)]
    refine integral_congr_ae ?_
    filter_upwards [hR] with x hx
    have h := hx.covariant ι Φ u hu hΦ hΦ' f
    simp only [hT] at h
    exact h
  · -- the majorant
    rw [← integral_finsetSum _ fun ι _ => hbint ι]
    refine integral_mono_ae (integrable_finsetSum _ fun ι _ => hbint ι) hBint ?_
    filter_upwards [hR] with x hx
    exact hx.majorant q r s hs

end WalkFamilies
end CoreLean

end
