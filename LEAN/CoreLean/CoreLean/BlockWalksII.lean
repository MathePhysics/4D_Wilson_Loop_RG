module

public import CoreLean.BlockWalksI
public import CoreLean.AnalyticSeries

@[expose] public section

/-! # `lem:block-walks`(ii), first part: the truncated sums are defined, local, covariant, and holomorphic

BALABAN_CORE.tex, l. 10238, 10249. For a family `(𝒦_ι)` of walk terms from data to data and a set `s` of indices whose
walks have `X(ω(ι)) ⊂ Y`, at the quadruples admissible on `Y`:

* `term_clm_le`: `‖𝒦_ι‖ ≤ (Σ_ya_y^p)#𝐁 · b_ι` at a quadruple admissible on `X(ω(ι))` (the data norm is dominated by the
  sum of the block norms with the constant `1`, independently of the configuration);
* `trunc_summable`: `Σ_{ι ∈ s}𝒦_ι` converges in the operator norm (`Σ_ιb_ι < ∞` by (W3));
* `trunc_local`: it depends on the quadruple on `Y` only ((W2) termwise);
* `trunc_cov`: `1_T(Σ𝒦_ι)1_T` is covariant (termwise, with the action a continuous linear map, `actL`);
* `trunc_analytic`: if `𝔔` is a family of local domains, `w ↦ 1_T(Σ_{ι ∈ s}𝒦_ι(Quad.move U (v + φw)))1_T` is
  holomorphic at `0` for every complex-linear `φ` with `𝔤^c`-valued `v + φw`: the quadruples are admissible on `Y` for
  `w` near `0` (`IsLocalDomains`: openness among the `𝔤^c`-valued pairs, at finitely many `(□, r)`), each term is
  holomorphic there ((W2)), bounded by a constant times `b_ι`, and a uniformly summable series of holomorphic maps is
  holomorphic (`AnalyticSeries.analyticAt_tsum`). This is the holomorphy of the core, in the `𝔤^c`-valued variables. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- Evaluation of a convergent series of operators. -/
lemma clm_tsum_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {ι : Type*} {T : ι → E →L[ℂ] F} (h : Summable T) (x : E) :
    (∑' i, T i) x = ∑' i, T i x := by
  have := (h.hasSum.mapL (ContinuousLinearMap.apply ℂ F x)).tsum_eq
  simp only [ContinuousLinearMap.apply_apply] at this
  exact this.symm

omit [NeZero N] in
lemma clm_summable_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {ι : Type*} {T : ι → E →L[ℂ] F} (h : Summable T) (x : E) : Summable fun i => T i x := by
  simpa only [ContinuousLinearMap.apply_apply] using h.mapL (ContinuousLinearMap.apply ℂ F x)

/-- **The gauge action on the data**, as a continuous linear map. -/
def actL (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := (dataKind (N := N) S).act u
      map_add' := fun f g => by
        funext c
        simp only [dataKind, Pi.add_apply, Ad, mul_add, add_mul]
      map_smul' := fun a f => by
        funext c
        simp only [dataKind, Pi.smul_apply, RingHom.id_apply]
        exact Ad_smul _ _ _ }

lemma actL_apply (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (f : LBond S → Matrix (Fin N) (Fin N) ℂ) : actL u f = (dataKind (N := N) S).act u f := rfl

section Trunc

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ}
  {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

/-- The constant of the operator bound of the terms of a family on the data. -/
def dataConst (S : SeqDom) (p : ℤ) : ℝ := (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) * (Fintype.card (Bp S) : ℝ)

lemma dataConst_nonneg (S : SeqDom) (p : ℤ) : 0 ≤ dataConst S p :=
  mul_nonneg (Finset.sum_nonneg fun y _ => zpow_nonneg (vectorBlockSpacing_pos S y.1).le _) (Nat.cast_nonneg _)

open Classical in
/-- **The operator norm of a term**, at a quadruple admissible on its walk: `‖𝒦_ι‖ ≤ (Σ_ya_y^p)#𝐁 · b_ι`. -/
lemma term_clm_le (hRM : S.L ≤ S.R * S.L ^ S.mM) (hδ : 0 ≤ δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (ι : I) (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 (ω ι).X Φ) : ‖K ι Φ‖ ≤ dataConst S p * b ι := by
  have hκ := dataKind_isBlockNorm (N := N) S hRM
  have hC : ∀ g : LBond S → Mat, ‖g‖ ≤ 1 * ∑ y, (dataKind (N := N) S).blk Φ.U g y := fun g => by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun y _ => dataKind_blk_nonneg S Φ.U g y)).mpr
      fun c => ?_
    exact (le_dataKind_blk S Φ.U g rfl).trans
      (Finset.single_le_sum (fun y _ => dataKind_blk_nonneg S Φ.U g y) (Finset.mem_univ _))
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (dataConst_nonneg S p) (hK.b_nonneg ι)) fun f => ?_
  have h1 := term_norm_le hK hκ hκ hδ Φ ι hΦ f hC
  have h2 : ∀ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y' ≤ ‖f‖ := fun y' =>
    dataKind_blk_le S Φ.U f y' (fun c _ => norm_le_pi_norm f c) (norm_nonneg _)
  have h3 : ∑ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y' ≤ (Fintype.card (Bp S) : ℝ) * ‖f‖ := by
    calc _ ≤ ∑ _y' : Bp S, ‖f‖ := Finset.sum_le_sum fun y' _ => h2 y'
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h4 : ∑ y : Bp S, vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y' ≤
      (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) * ((Fintype.card (Bp S) : ℝ) * ‖f‖) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left h3
      (zpow_nonneg (vectorBlockSpacing_pos S y.1).le _)
  calc ‖K ι Φ f‖ ≤ (max 1 0 * ∑ y : Bp S, vectorBlockSpacing S y.1 ^ p *
        ∑ y' : Bp S, (dataKind (N := N) S).blk Φ.U f y') * b ι := h1
    _ ≤ (max 1 0 * ((∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) * ((Fintype.card (Bp S) : ℝ) * ‖f‖))) * b ι :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (le_max_right _ _)) (hK.b_nonneg ι)
    _ = dataConst S p * b ι * ‖f‖ := by
        rw [max_eq_left zero_le_one]
        unfold dataConst
        ring

lemma b_summable (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) : Summable b :=
  summable_of_sum_le hK.b_nonneg fun u => sum_b_le hK u

/-- **The truncated series converges** at the quadruples admissible on `Y`. -/
lemma trunc_summable (hRM : S.L ≤ S.R * S.L ^ S.mM) (hδ : 0 ≤ δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (s : Set I)
    (Y : Set (Site (SequenceAverages.N0 S))) (hs : ∀ ι ∈ s, (ω ι).X ⊆ Y) (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 Y Φ) : Summable fun t : s => K t.1 Φ :=
  Summable.of_norm_bounded (((b_summable hK).subtype (· ∈ s)).mul_left (dataConst S p)) fun t =>
    term_clm_le hRM hδ hK t.1 Φ (hΦ.mono (hs t.1 t.2))

/-- **The truncated series depends on the quadruple on `Y` only.** -/
lemma trunc_local (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (s : Set I)
    (Y : Set (Site (SequenceAverages.N0 S))) (hs : ∀ ι ∈ s, (ω ι).X ⊆ Y) (Φ Φ' : Quad S N) (h : Φ.EqOn Φ' Y) :
    ∑' t : s, K t.1 Φ = ∑' t : s, K t.1 Φ' :=
  tsum_congr fun t => hK.local_quad t.1 Φ Φ' (h.mono (hs t.1 t.2))

open Classical in
/-- **The truncated operator is covariant.** -/
lemma trunc_cov (hRM : S.L ≤ S.R * S.L ^ S.mM) (hδ : 0 ≤ δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (s : Set I)
    (Y : Set (Site (SequenceAverages.N0 S))) (hs : ∀ ι ∈ s, (ω ι).X ⊆ Y) (T : Set (LBond S)) (Φ : Quad S N)
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.complexified)
    (hΦ : Admissible hD RW 𝔔 Y Φ) (hΦu : Admissible hD RW 𝔔 Y (Φ.gauge u)) (f : LBond S → Mat) :
    restrBonds T ((∑' t : s, K t.1 (Φ.gauge u)) (restrBonds T ((dataKind S).act u f))) =
      (dataKind S).act u (restrBonds T ((∑' t : s, K t.1 Φ) (restrBonds T f))) := by
  have hs1 := trunc_summable hRM hδ hK s Y hs Φ hΦ
  have hs2 := trunc_summable hRM hδ hK s Y hs (Φ.gauge u) hΦu
  have hcov : ∀ t : s, K t.1 (Φ.gauge u) ((dataKind S).act u (restrBonds T f)) =
      actL u (K t.1 Φ (restrBonds T f)) := fun t =>
    hK.covariant t.1 Φ u hu (hΦ.mono (hs t.1 t.2)) (hΦu.mono (hs t.1 t.2)) _
  rw [restr_act, clm_tsum_apply hs2, tsum_congr hcov,
    ← (actL u).map_tsum (clm_summable_apply hs1 (restrBonds T f)), ← clm_tsum_apply hs1, actL_apply, restr_act]

open Classical in
/-- **The truncated operator is holomorphic** in the `𝔤^c`-valued variables, at the quadruples admissible on `Y`,
for a family of local domains. -/
theorem trunc_analytic (hRM : S.L ≤ S.R * S.L ^ S.mM) (hδ : 0 ≤ δ)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (h𝔔 : IsLocalDomains G 𝔔) (s : Set I)
    (Y : Set (Site (SequenceAverages.N0 S))) (hs : ∀ ι ∈ s, (ω ι).X ⊆ Y) (T : Set (LBond S))
    (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (hv : ∀ w, LieCQuad G (v + φ w)) (hΦ : Admissible hD RW 𝔔 Y (Quad.move U v)) :
    AnalyticAt ℂ (fun w => (restrBonds T).comp ((∑' t : s, K t.1 (Quad.move U (v + φ w))).comp (restrBonds T)))
      0 := by
  -- the quadruples are admissible on `Y` near `0`
  have htend : Tendsto (fun w => v + φ w) (𝓝 (0 : W)) (𝓝 v) := by
    have hc : Continuous fun w : W => v + φ w := continuous_const.add φ.continuous
    simpa using hc.tendsto 0
  have hv0 : LieCQuad G v := by simpa using hv 0
  have hall : ∀ i : Cube S hM hR × Fin (RW + 1), ∀ᶠ w in 𝓝 (0 : W),
      (toDomainsDirichlet S hM hR hD).InD i.1 → enl i.1 ((i.2 : ℕ) + 9) ⊆ Y →
        Quad.move U (v + φ w) ∈ 𝔔 i.1 i.2 := by
    intro i
    by_cases h1 : (toDomainsDirichlet S hM hR hD).InD i.1 ∧ enl i.1 ((i.2 : ℕ) + 9) ⊆ Y
    · have h2 := h𝔔.2 i.1 i.2 U v hv0 (hΦ i.1 i.2 h1.1 (Nat.lt_succ_iff.mp i.2.2) h1.2)
      filter_upwards [htend.eventually h2] with w hw
      exact fun _ _ => hw (hv w)
    · exact Filter.Eventually.of_forall fun w h2 h3 => absurd ⟨h2, h3⟩ h1
  have hev : ∀ᶠ w in 𝓝 (0 : W), Admissible hD RW 𝔔 Y (Quad.move U (v + φ w)) := by
    filter_upwards [Filter.eventually_all.mpr hall] with w hw
    intro q r hq hr hsub
    exact hw (q, ⟨r, Nat.lt_succ_of_le hr⟩) hq hsub
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  -- the terms, composed with the restrictions
  let L : ((LBond S → Mat) →L[ℂ] (LBond S → Mat)) →L[ℂ] ((LBond S → Mat) →L[ℂ] (LBond S → Mat)) :=
    (ContinuousLinearMap.compL ℂ (LBond S → Mat) (LBond S → Mat) (LBond S → Mat) (restrBonds T)).comp
      ((ContinuousLinearMap.compL ℂ (LBond S → Mat) (LBond S → Mat) (LBond S → Mat)).flip (restrBonds T))
  have hfa : ∀ t : s, AnalyticOnNhd ℂ
      (fun w => (restrBonds T).comp ((K t.1 (Quad.move U (v + φ w))).comp (restrBonds T))) (Metric.ball 0 ε) :=
    fun t w hw => by
      -- (W2) at `v + φw` along `φ`, translated to `w`
      have h1 := hK.holo t.1 U (v + φ w) φ (fun w'' => by
        have := hv (w + w'')
        rwa [map_add, ← add_assoc] at this) ((hball w hw).mono (hs t.1 t.2))
      have h2 : AnalyticAt ℂ (fun w' : W => w' - w) w := analyticAt_id.sub analyticAt_const
      have h1' : AnalyticAt ℂ (fun w'' => K t.1 (Quad.move U (v + φ w + φ w''))) ((fun w' : W => w' - w) w) := by
        simpa using h1
      have h3 := AnalyticAt.comp (g := fun w'' => K t.1 (Quad.move U (v + φ w + φ w'')))
        (f := fun w' : W => w' - w) h1' h2
      have h4 : (fun w'' => K t.1 (Quad.move U (v + φ w + φ w''))) ∘ (fun w' : W => w' - w) =
          fun w' => K t.1 (Quad.move U (v + φ w')) := by
        funext w'
        show K t.1 (Quad.move U (v + φ w + φ (w' - w))) = K t.1 (Quad.move U (v + φ w'))
        rw [show v + φ w + φ (w' - w) = v + φ w' by rw [map_sub]; abel]
      rw [h4] at h3
      exact analyticAt_comp_clm analyticAt_const (analyticAt_comp_clm h3 analyticAt_const)
  have hfb : ∀ t : s, ∀ w ∈ Metric.ball (0 : W) ε,
      ‖(restrBonds T).comp ((K t.1 (Quad.move U (v + φ w))).comp (restrBonds T))‖ ≤
        ‖restrBonds (N := N) T‖ * ‖restrBonds (N := N) T‖ * (dataConst S p * b t.1) := fun t w hw => by
    have h1 := term_clm_le hRM hδ hK t.1 _ ((hball w hw).mono (hs t.1 t.2))
    calc ‖(restrBonds T).comp ((K t.1 (Quad.move U (v + φ w))).comp (restrBonds T))‖
        ≤ ‖restrBonds (N := N) T‖ * (‖K t.1 (Quad.move U (v + φ w))‖ * ‖restrBonds (N := N) T‖) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ ≤ ‖restrBonds (N := N) T‖ * (dataConst S p * b t.1 * ‖restrBonds (N := N) T‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by ring
  have hMs : Summable fun t : s => ‖restrBonds (N := N) T‖ * ‖restrBonds (N := N) T‖ * (dataConst S p * b t.1) :=
    (((b_summable hK).subtype (· ∈ s)).mul_left (dataConst S p)).mul_left _
  refine (AnalyticSeries.analyticAt_tsum hε hfa hfb hMs).congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : W) hε] with w hw
  exact (L.map_tsum (trunc_summable hRM hδ hK s Y hs _ (hball w hw))).symm

end Trunc

end WalkFamilies
end CoreLean

end
