module

public import CoreLean.LAPermDirect2
public import CoreLean.MinSums5
public import CoreLean.SS6p

@[expose] public section

/-! # The invariance of the direct part of an old term at a real pair

BALABAN_CORE.tex, `prop:localised-action`(ii), (vi), and `cor:second-family-pairs`, the invariance of the third term. The function
`𝖪_𝔠 = ∫₀¹ ∂_τ 𝐄(X, (t + τζ)𝓗 over q, z)|_{τ = 0} dt` is read at a field `𝓗` with values in `𝔤^c`, also when the pair `q` is real, since
`𝓗` depends on the complex parameters of the walks. A family of terms which is invariant at the real pairs only (`def:other-terms`(i)) gives
`𝖪_𝔠(q^u, Ad_u𝓗) = 𝖪_𝔠(q, 𝓗)` at a real pair `q` by continuation (F626): for a field `𝐀` with values in `𝔤^c` let
`𝐀_w = ½(𝐀 + 𝐀^*) + w(𝐀 - 𝐀^*)/2i` (`fieldLine`), which is `𝐀` at `w = i` and has values in `𝔤` at real `w`. The terms at the pairs moved by
`𝐀_w` over `q` and by `Ad_u𝐀_w` over `q^u` are holomorphic in `w` for `|w| < 2` and agree at real `w`, hence at `w = i`
(`OldFamily.movedPair_gauge_real`). The pairs over `q^u` lie in the class of the terms, since `q^u` is a representative with the real
part `U^u` (`RealTransform`; the bounds of the fields are invariant, `FieldBounds.gauge`).
* `FieldBounds.gauge`, `RealTransform`, `OldFamily.movedPair_gauge_real`, `KDirect_gauge_real`. -/

open Set Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices WalkFamilies SequenceAverages SequenceIndex SequenceOperators LatticePaths StepCubes RetainedUnit PairConcrete RetainedVariational
  RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The bounds `eq:direct-field` are invariant under the gauge transformations with values in `G`**, at a real part which agrees with `U^u`
on the bonds of `X`. -/
theorem FieldBounds.gauge {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} (hjk : j ≤ S.k) (hN : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.carrier) {U V : Config N (SequenceAverages.N0 S)}
    (hV : ∀ μ y, y ∈ bondsOf (fineSet S X) μ → V μ y = U.gauge u μ y) {βd h : ℝ} {H : Form1 N (SequenceAverages.N0 S)}
    (hF : FieldBounds S X j U βd h H) : FieldBounds S X j V βd h (AdF1 u H) := by
  have hun : ∀ z, ((u z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun z => G.unitary _ (hu z)
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hgrad : ∀ i : Fin 4 × Fin 4, Transports.gradU (aC S) (U.gauge u) (AdF1 u H) i = fun x => Ad (u x) (Transports.gradU (aC S) U H i x) :=
    fun i => by
      show Dfw (aC S) (U.gauge u) i.1 (AdF0 u (H i.2)) = _
      rw [Dfw_gauge]
      rfl
  refine ⟨?_, ?_, ?_⟩
  · have e : sup1On S X (AdF1 u H) = sup1On S X H := by
      unfold sup1On supOn
      exact congrArg sSup (Set.image_congr fun q _ => SupportCont.opNorm_Ad_unitary (hun q.2) _)
    rw [e]; exact hF.sup
  · have e : supGradOn S X (U.gauge u) (AdF1 u H) = supGradOn S X U H := by
      unfold supGradOn supOn
      refine congrArg sSup (Set.image_congr fun q _ => ?_)
      rw [hgrad]
      exact SupportCont.opNorm_Ad_unitary (hun q.2.2) _
    have hle := supGradOn_restrict (S := S) (X := X) (Y := X) subset_rfl hV (A := AdF1 u H) (A' := AdF1 u H) (fun _ _ _ => rfl)
    rw [e] at hle
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans hF.grad
  · have e1 := holderGradOn_congrU (β := βd) (A := AdF1 u H) hjk hN hV
    have e2 : holderGradOn S X j (U.gauge u) βd (AdF1 u H) = holderGradOn S X j U βd H := by
      unfold holderGradOn
      rw [show Transports.gradU (aC S) (U.gauge u) (AdF1 u H) = fun i x => Ad (u x) (Transports.gradU (aC S) U H i x) from funext hgrad]
      exact holderNormOn_gauge_unitary S.L j U u hun βd _ _
    rw [e1, e2]
    exact hF.holder

/-- **A real pair and its transform**: the pair `q` has values in `G` and `𝔤`, and `q^u` is a representative of the space with half the radii
whose real part is `U^u`. -/
structure RealTransform (Q : PairSetting hG S) (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) (α₀ α₁ : ℝ) (q : PairOn (N := N) S X)
    (U : SupportedConfig S (fineSet S X) N) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  fst : ∀ b, q.1 b ∈ G.carrier
  snd : ∀ b, q.2 b ∈ G.lie
  rep : ∃ U' A', PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) (gaugePair S u q) U' A' ∧
    ∀ μ x, x ∈ bondsOf (fineSet S X) μ → supportedConfigValue S (fineSet S X) U' μ x = (supportedConfigValue S (fineSet S X) U).gauge u μ x

/-- The transform of a real pair is real. -/
theorem gaugePair_real {X : Set (Tor (ellT S.L S.mT))} {q : PairOn (N := N) S X} (h1 : ∀ b, q.1 b ∈ G.carrier) (h2 : ∀ b, q.2 b ∈ G.lie)
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    (∀ b, (gaugePair S u q).1 b ∈ G.carrier) ∧ ∀ b, (gaugePair S u q).2 b ∈ G.lie := by
  refine ⟨fun b => ?_, fun b => ?_⟩
  · show u b.val.2 * supportedConfigValue S (fineSet S X) q.1 b.val.1 b.val.2 * (u (b.val.2 + unit _ b.val.1))⁻¹ ∈ G.carrier
    rw [configValue_on S _ b.property]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hu _) (h1 _)) (G.carrier.inv_mem (hu _))
  · show Ad (u b.val.2) (formValue S X q.2 b.val.1 b.val.2) ∈ G.lie
    rw [formValue_on S _ b.property]
    exact G.Ad_mem_lie (hu _) (h2 _)

/-- **The invariance of a term at the pairs moved over a real pair** by a field with values in `𝔤^c` (see the module documentation). -/
theorem OldFamily.movedPair_gauge_real (hComplex : G.carrier ≤ G.complexified) {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ}
    (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))} (hX : IsLocDomain S j X) {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j ∩ X)
    {q : PairOn (N := N) S X} (h1 : ∀ b, q.1 b ∈ G.carrier) (h2 : ∀ b, q.2 b ∈ G.lie) {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : ∀ x, u x ∈ G.carrier) {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lieC)
    {U : SupportedConfig S (fineSet S X) N} (hm₀ : ∀ w : ℂ, ‖w‖ < 2 → (movedPair S hG q (fieldLine A w) 0, U) ∈ T.dom.over X)
    (hm' : ∀ w : ℂ, ‖w‖ < 2 → movedPair S hG (gaugePair S u q) (AdF1 u (fieldLine A w)) 0 ∈ pairSpace₂ Q j X α₀ α₁) :
    T.E X (movedPair S hG (gaugePair S u q) (AdF1 u A) 0) z = T.E X (movedPair S hG q A 0) z := by
  have hm : ∀ w : ℂ, ‖w‖ < 2 → movedPair S hG q (fieldLine A w) 0 ∈ T.dom.set X := fun w hw => T.dom.over_set X _ _ (hm₀ w hw)
  have huC : ∀ x, u x ∈ G.complexified := fun x => hComplex (hu x)
  have hui : ∀ x, (u x)⁻¹ ∈ G.carrier := fun x => G.carrier.inv_mem (hu x)
  have hq1 : ∀ b, q.1 b ∈ G.complexified := fun b => hComplex (h1 b)
  have hq2 : ∀ b, q.2 b ∈ G.lieC := fun b => G.lie_subset_lieC (h2 b)
  obtain ⟨g1, g2⟩ := gaugePair_real h1 h2 hu
  -- the transform by `u⁻¹` of the pair moved over `q^u`
  have hback₀ : ∀ w : ℂ, ‖w‖ < 2 →
      (gaugePair S (fun x => (u x)⁻¹) (movedPair S hG (gaugePair S u q) (AdF1 u (fieldLine A w)) 0), U) ∈ T.dom.over X :=
    fun w hw => by
      have hcov := movedPair_gauge S hG q (fieldLine A w) huC
      exact T.dom.over_interior X _ U (hm₀ w hw) _ (pairSpace₂_of_interior S (T.dom.set_sub X (hm w hw)) hcov.1 hcov.2
        (movedPair_gauge_mem S hG huC hq1 hq2 (fieldLine_lieC hG hA w))) hcov.1 hcov.2
  have hback := fun w hw => T.dom.over_set X _ _ (hback₀ w hw)
  have hmem₀ : ∀ w : ℂ, ‖w‖ < 2 → (movedPair S hG (gaugePair S u q) (AdF1 u (fieldLine A w)) 0,
      restrictSupport S (fineSet S X) ((supportedConfigValue S (fineSet S X) U).gauge u)) ∈ T.dom.over X := fun w hw => by
    have h := T.dom.over_gauge X _ _ (hback₀ w hw) u hu
    rw [gaugePair_inv S (movedPair S hG (gaugePair S u q) (AdF1 u (fieldLine A w)) 0) u] at h
    exact h (hm' w hw)
  have hmem := fun w hw => T.dom.over_set X _ _ (hmem₀ w hw)
  -- the holomorphy in `w`
  have hline : ∀ w : ℂ, DifferentiableAt ℂ (fun w : ℂ => fieldLine A w) w := fun w => by unfold fieldLine; fun_prop
  have hlineA : ∀ w : ℂ, DifferentiableAt ℂ (fun w : ℂ => AdF1 u (fieldLine A w)) w := fun w =>
    differentiableAt_pi.2 fun μ => differentiableAt_pi.2 fun x => by
      show DifferentiableAt ℂ (fun w : ℂ => ((u x : GLN) : Mat) * fieldLine A w μ x * ((u x)⁻¹ : GLN)) w
      exact ((differentiableAt_pi.1 (differentiableAt_pi.1 (hline w) μ) x).const_mul _).mul_const _
  have hball : ∀ w ∈ Metric.ball (0 : ℂ) 2, ∀ᶠ v in 𝓝 w, ‖v‖ < 2 := fun w hw =>
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun v hv => mem_ball_zero_iff.1 hv
  have han : AnalyticOnNhd ℂ (fun w : ℂ => T.E X (movedPair S hG q (fieldLine A w) 0) z) (Metric.ball 0 2) := fun w hw =>
    T.analyticAt_comp hX hz (Eventually.of_forall fun v => movedPair_coords_differentiableAt hG (fun _ : ℂ => q) (fun w : ℂ => fieldLine A w)
      (fun _ => 0) (differentiableAt_const _) (hline v) (differentiableAt_const _))
      ((hball w hw).mono fun v hv => ⟨hm₀ v hv, pairSpace₂_manifold hComplex (T.dom.set_sub X (hm v hv))⟩)
  have han' : AnalyticOnNhd ℂ (fun w : ℂ => T.E X (movedPair S hG (gaugePair S u q) (AdF1 u (fieldLine A w)) 0) z) (Metric.ball 0 2) :=
    fun w hw => T.analyticAt_comp hX hz (Eventually.of_forall fun v => movedPair_coords_differentiableAt hG (fun _ : ℂ => gaugePair S u q)
      (fun w : ℂ => AdF1 u (fieldLine A w)) (fun _ => 0) (differentiableAt_const _) (hlineA v) (differentiableAt_const _))
      ((hball w hw).mono fun v hv => ⟨hmem₀ v hv, pairSpace₂_manifold hComplex (hm' v hv)⟩)
  -- the equality at real `w`
  have hreal : ∀ᶠ t : ℝ in 𝓝 0, T.E X (movedPair S hG (gaugePair S u q) (AdF1 u (fieldLine A (t : ℂ))) 0) z =
      T.E X (movedPair S hG q (fieldLine A (t : ℂ)) 0) z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) two_pos] with t ht
    have ht2 : ‖(t : ℂ)‖ < 2 := (Complex.norm_real t).trans_lt (mem_ball_zero_iff.1 ht)
    have hcov := movedPair_gauge S hG q (fieldLine A (t : ℂ)) huC
    obtain ⟨r1, r2⟩ := movedPair_real S hG g1 g2 (A := AdF1 u (fieldLine A (t : ℂ))) fun μ x => G.Ad_mem_lie (hu x) (fieldLine_real hG hA t μ x)
    exact (T.gauge_inv X hX z hz _ (hmem _ ht2) r1 r2 (fun x => (u x)⁻¹) hui).symm.trans
      (T.interior_local X hX z hz _ (hback _ ht2) _ (hm _ ht2) hcov.1 hcov.2)
  have key := eq_of_real_line (E := ℂ) (F := ℂ) (fun w => T.E X (movedPair S hG (gaugePair S u q) (AdF1 u (fieldLine A w)) 0) z)
    (fun w => T.E X (movedPair S hG q (fieldLine A w) 0) z) id (by norm_num : (1 : ℝ) < 2) han' han hreal
  simp only [id] at key
  rwa [fieldLine_I hG hA] at key

/-- **`𝖪_𝔠` of the first kind is invariant at a real pair**, for every field with values in `𝔤^c` (see the module documentation). -/
theorem KDirect_gauge_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {E₀ κ : ℝ} (T : OldFamily Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
    ∀ {z : Tor (ellT S.L S.mT)}, z ∈ S.TL j ∩ X → ∀ {h c : ℝ}, 0 < h → 0 ≤ c → h ≤ c₁₅ * min α₀ α₁ / 3 →
    ∀ (i : GIdx S n), ZetaBounds S X j c (zetaSite i) →
    ∀ {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ}, T.dom.ArgRep X q U A' →
      2 * (S.L ^ j + 2) < SequenceAverages.N0 S →
    ∀ {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h H →
    ∀ u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) → RealTransform Q j X α₀ α₁ q U u →
      KDirect (n := n) hG T.E z i (gaugePair S u q) (AdF1 u H) = KDirect (n := n) hG T.E z i q H := by
  obtain ⟨a, c1, ha, hc1, hST⟩ := shifted_term G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a', c2, ha', hc2, hSS⟩ := space_stability_ii G hG hGc hconn R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨min a a', min c1 c2 / 2, lt_min ha ha', by have := lt_min hc1 hc2; positivity, ?_⟩
  intro S n Q hSL hSame hϱ hM j hjk α₀ α₁ hα₀ hα₁ hα₀a hα₁a E₀ κ T X hX z hz h c hh hc hhα i hζ q U A' hq hN H hH hF u hu hR
  obtain ⟨-, -, hB⟩ := hST S Q hSL hSame hϱ hM hjk hα₀ hα₁ (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T hX hz
  obtain ⟨U', B', hU', hUU⟩ := hR.rep
  have hm0 : 0 ≤ min α₀ α₁ := le_min hα₀ hα₁
  have h61 : 6 * h ≤ c1 * min α₀ α₁ := by
    have := mul_le_mul_of_nonneg_right (min_le_left c1 c2) hm0; linarith only [this, hhα]
  have h62 : 6 * h ≤ c2 * min α₀ α₁ := by
    have := mul_le_mul_of_nonneg_right (min_le_right c1 c2) hm0; linarith only [this, hhα]
  have hUG : ∀ μ x, supportedConfigValue S (fineSet S X) U μ x ∈ G.carrier := fun μ x => by
    unfold supportedConfigValue
    split_ifs
    · exact hq.rep.real_mem _
    · exact G.carrier.one_mem
  have h0l : ∀ y, (0 : Form0 N (SequenceAverages.N0 S)) y ∈ G.lieC := fun _ => (G.lieCSubmodule hG).zero_mem
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  -- the restricted field and its bounds
  have hBl : ∀ μ x, restrictH X H μ x ∈ G.lieC := restrictH_lie hG hH
  have hBF : FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd h (restrictH X H) :=
    hF.congr hN fun μ x hx => (restrictH_eq H hx).symm
  have hBζ := FieldBounds.zeta hjk hUG Q.βd_lt_one.le hc hBF hζ
  have h3c : 0 < 1 + 3 * c := by linarith only [hc]
  unfold KDirect
  rw [restrictH_AdF1]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have ht' : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact ht.2
  unfold directTerm
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (inv_pos.2 h3c)] with τ hτ
  have hτ' : ‖τ‖ ≤ (1 + 3 * c)⁻¹ := (mem_ball_zero_iff.1 hτ).le
  -- the field at `t` and `τ`
  set A : Form1 N (SequenceAverages.N0 S) := ((t : ℝ) : ℂ) • restrictH X H + τ • zetaField S (zetaSite i) (restrictH X H) with hAd
  have hAl : ∀ μ x, A μ x ∈ G.lieC := fun μ x => (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_mem _ (hBl μ x))
    ((G.lieCSubmodule hG).smul_mem τ ((G.lieCSubmodule hG).smul_mem _ (hBl μ x)))
  have hAF : FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd (2 * h) A :=
    ((hBF.smul ht').add (hBζ.smul hτ')).mono_h (le_of_eq (by field_simp; ring))
  have hL : ∀ w : ℂ, ‖w‖ < 2 → FieldBounds S X j (supportedConfigValue S (fineSet S X) U) Q.βd (6 * h) (fieldLine A w) := fun w hw =>
    (hAF.real_line hUG hw.le).mono_h (le_of_eq (by ring))
  have hAA : ((t : ℝ) : ℂ) • AdF1 u (restrictH X H) + τ • zetaField S (zetaSite i) (AdF1 u (restrictH X H)) = AdF1 u A :=
    funext fun ν => funext fun y => by simp only [hAd, AdF1, zetaField, Pi.add_apply, Pi.smul_apply, Ad_add, Ad_smul]
  rw [hAA]
  have h6 : 0 ≤ 6 * h := by linarith only [hh]
  refine T.movedPair_gauge_real (U := U) hComplex hX hz hR.fst hR.snd hu hAl (fun w hw => ?_) fun w hw => ?_
  · have hw := hL w hw
    exact hB U (q, fieldLine A w, 0) ⟨A', hq, fieldLine_lieC hG hAl w, h0l, 6 * h, h61, hw.sup, hw.grad, hw.holder,
      by rw [sup0On_zero, mul_zero]; exact h6, by rw [holder0On_zero, mul_zero]; exact h6⟩
  · have hw := (hL w hw).gauge hjk hN hu hUU
    exact (hSS S Q hSL hSame hϱ hM hjk hα₀ hα₁ (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) hU' (AdF1 u (fieldLine A w))
      (fun μ x => GaugeGroup.Ad_mem_lieC hG (hComplex (hu x)) (fieldLine_lieC hG hAl w μ x)) 0 h0l h62 hw.sup hw.grad hw.holder
      (by rw [sup0On_zero, mul_zero]; exact h6) (by rw [holder0On_zero, mul_zero]; exact h6)).2

end RetainedSmallField

end CoreLean

end
