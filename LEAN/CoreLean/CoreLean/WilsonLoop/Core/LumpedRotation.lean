module

public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.MembershipTwist
public import CoreLean.WilsonLoop.Core.PointGauge
public import CoreLean.WilsonLoop.Core.RotationTwist
public import CoreLean.WilsonLoop.Core.TwistInterpolation

/-!
# Rotations at the anchors of a component — `prop:lumped-rotations`(i), (ii)

The interpolation is taken in the fixed gauges of the boxes of the anchors.
The rotation acts on the two entries of the pair and leaves its gauge field and real point fixed.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LumpedRotation

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete LatticePaths RetainedGauge Transports

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)} {r : Root S N}
  {P R : PairData S N} {n : ℕ} {𝒜 : Finset (Site (SequenceAverages.N0 S))}
  {v : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) →
    (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {g : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {ν rG : ℝ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The zero-form of `prop:lumped-rotations`(i). Only values on the anchors enter the sum. -/
def form (n : ℕ) (𝒜 : Finset Fine) (v : Fine → Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (g : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Form0 N (SequenceAverages.N0 S) :=
  twistInterp n 𝒜 v (invExponent g)

/-- The rotation `w = exp(iλ_σ)` of `prop:lumped-rotations`. -/
def rotation (n : ℕ) (𝒜 : Finset Fine) (v : Fine → Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (g : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  twistGauge (form n 𝒜 v g)

/-- The transformed pair of `prop:lumped-rotations`(ii). -/
def pair (P : PairData S N) (w : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) : PairData S N :=
  ⟨P.j, P.Ω, P.X, P.Ub.gauge w, fun μ x ↦ Ad (w x) (P.J μ x), P.U⟩

/-- Sites within one spacing of a box of an anchor. -/
def near (S : SeqDom) (n : ℕ) (𝒜 : Finset (Site (SequenceAverages.N0 S))) :
    Set (Tor (ellT S.L S.mT)) :=
  {x | ∃ y ∈ 𝒜, ∃ z ∈ pointBox S n y, dist x (S.ef z) ≤ sp S.L S.k n}

/-- The domains used to read the room in (E1), (E3) and (E4) on the top layer. -/
def layers (P : PairData S N) (𝒜 : Finset Fine) (i : ℕ) : Set Torus :=
  if i = P.j then P.Ω i ∩ near S P.j 𝒜 else P.Ω i

/-- The loss `ϖ` with the constants `C_tw = 2¹⁴` and `C_int = 2⁷` of `def:other-terms`(iii). -/
def margin (ρ : StepRadii) (n : ℕ) (ν : ℝ) : ℝ :=
  2 * 2 ^ 14 * 2 ^ 7 * ν / ρ.ρ₁ n

/-- The reduced factor at the sites near the anchors, with the usual factors on lower layers. -/
def factor (ρ : StepRadii) (n : ℕ) (ν : ℝ) (i : ℕ) : ℝ :=
  if i = n then ρ.θ - margin ρ n ν else ρ.factor .strict n (min i n)

open Blocks

omit [NeZero N] in
theorem pointBox_subset {y x : Fine} (hx : x ∈ pointBox S n y) :
    x ∈ siteBox y (S.L ^ n / 3) := by
  refine mem_siteBox.2 (dinf_le_iff.2 fun μ ↦ (Nat.le_div_iff_mul_le (by decide)).2 ?_)
  have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).1 (hx μ)
  rw [Pi.sub_apply, ← Int.cast_abs, ← Nat.cast_natAbs] at h
  unfold cd
  exact_mod_cast h

omit [NeZero N] in
/-- The point gauge of `lem:twist-interpolation` obtained by restricting a gauge of (E2).
Outside the bonds of the box we extend the Lie algebra field by zero. -/
theorem pointGauge_of_small {U : Config N (SequenceAverages.N0 S)} {y : Fine} {w : Fine → G.carrier}
    (hw : IsSmallGaugeOn G (a0 S) U (siteBox y (S.L ^ n / 3)) (sp S.L S.k n) 1 w) :
    ∃ B, PointGauge G S U n y (fun x ↦ w x) B := by
  classical
  obtain ⟨B,hB,hD⟩ := isSmallGaugeOn_iff.1 hw
  let D := siteBox y (S.L ^ n / 3)
  let F : Form1 N (SequenceAverages.N0 S) := fun μ x ↦
    if (μ,x) ∈ bondsIn D then B μ x else 0
  have hb {μ x} (h : x ∈ bondsOf (pointBox S n y) μ) : (μ,x) ∈ bondsIn D :=
    mem_bondsIn.2 ⟨pointBox_subset h.1, pointBox_subset h.2⟩
  have e {μ x} (h : x ∈ bondsOf (pointBox S n y) μ) : F μ x = B μ x := ite_eq_left (hb h)
  refine ⟨F, fun x ↦ (w x).2, ?_, ?_, ?_, ?_⟩
  · intro μ x
    unfold F
    split_ifs with h
    · exact (hB _ h).1
    · exact G.zero_mem_lie
  · intro μ x h
    rw [e h, smul_smul]
    exact (hB _ (hb h)).2.1
  · intro μ x h
    rw [e h]
    exact (hB _ (hb h)).2.2
  · intro μ κ x h
    have h₁ : x ∈ bondsOf (pointBox S n y) κ := ⟨h.1, h.2.2.1⟩
    have h₂ : x + unit _ μ ∈ bondsOf (pointBox S n y) κ := ⟨h.2.1, h.2.2.2⟩
    rw [dF, e h₂, e h₁]
    apply hD
    simp only [plaqCorners, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨pointBox_subset h.1, pointBox_subset h.2.1, pointBox_subset h.2.2.1,
      pointBox_subset h.2.2.2⟩

/-- **The gauges at the anchors** (`prop:lumped-rotations`(i)). The hypothesis on
the neighbourhood of each anchor is the inclusion in the top layer and in the domain
used in the proof of `lem:component-hypotheses`(i). -/
theorem exists_pointGauge (hP : P.IsExplicit Q ρ .strict) (hs : ScaleRoom S P.j)
    (hr : 10 * (S.L : ℝ) ^ S.mM * Q.Br * (ρ.θ * ρ.ρ₀ P.j) ≤ 1)
    {y : Fine} (hy : ∀ x, dinf x y ≤ 10 * S.L ^ (S.mM + P.j) → S.ef x ∈ P.X ∩ P.Ω P.j) :
    ∃ w B, PointGauge G S P.U P.j y w B := by
  have hpow := pow_pos S.Lpos P.j
  have hside : S.L ^ P.j ≤ S.L ^ (S.mM + P.j) :=
    Nat.pow_le_pow_right S.Lpos (Nat.le_add_left _ _)
  obtain ⟨B, hB, he, hsub, hdist⟩ :=
    (CoverBox.about y (S.L ^ P.j / 3)).exists_isSizedCube_superset
      (σ := S.L ^ (S.mM + P.j)) (pow_pos S.Lpos _) (by rw [CoverBox.side_about]; omega)
  have hofs : ofs (n := SequenceAverages.N0 S) 0 (fun μ ↦ ((y μ).val : ℤ)) = y := by
    funext μ
    simp [ofs]
  have hBy (z) (hz : z ∈ B.sites) : S.ef (ofs 0 z) ∈ P.X ∩ P.Ω P.j := by
    apply hy
    conv_lhs => rw [← hofs]
    apply dinf_ofs_le
    intro μ
    have h := hdist z hz (fun κ ↦ ((y κ).val : ℤ))
      (CoverBox.mem_sites_about.2 fun κ ↦ by rw [sub_self, abs_zero]; positivity) μ
    push_cast
    exact h.le
  have hb : 2 * (S.L ^ P.j / 3) + 1 < SequenceAverages.N0 S := by
    have hd : (↑(S.L ^ P.j / 3 : ℕ) : ℝ) * 3 ≤ (S.L : ℝ) ^ P.j := by
      exact_mod_cast Nat.div_mul_le_self (S.L ^ P.j) 3
    exact_mod_cast (show (2 : ℝ) * ↑(S.L ^ P.j / 3 : ℕ) + 1 < SequenceAverages.N0 S by
      linarith only [hd, hs.torus])
  have hsize : (B.side : ℝ) * a0 S / sp S.L S.k P.j * Q.Br *
      (ρ.gaugeFactor .strict * ρ.ρ₀ P.j) ≤ 1 := by
    rw [he, pow_add, StepRadii.gaugeFactor,
      show sp S.L S.k P.j = a0 S * (S.L : ℝ) ^ P.j by simp only [sp, a0]; ring]
    push_cast
    have ha := a0_pos S
    have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
    convert hr using 1
    field_simp
  obtain ⟨w,hw⟩ := HasGaugeOn.exists_siteBox hb
    (((hP.1.box_top B hB fun z hz ↦ (hBy z hz).2).mono fun z hz ↦
      ⟨hsub hz, (hBy z (hsub hz)).1⟩).mono_const hsize)
  exact ⟨_, pointGauge_of_small hw⟩

omit [NeZero N] in
theorem form_eq_zero_of_notMem (hs : ScaleRoom S n) {x : Fine}
    (hx : ∀ y ∈ 𝒜, x ∉ pointBox S n y) : form n 𝒜 v g x = 0 := by
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  obtain ⟨κ, hκ⟩ := not_forall.mp (hx y hy)
  have hR : 0 < (S.L : ℝ) ^ n / 3 := by linarith only [hs.big]
  have he : cutZ ((S.L : ℝ) ^ n / 3) (x - y) = 0 := by
    refine le_antisymm ((cutZ_le_cut1 _ κ).trans_eq ?_) (cutZ_nonneg _)
    apply profH_eq_zero
    rw [abs_div, abs_of_pos hR, le_div_iff₀ hR, one_mul]
    exact (lt_of_not_ge hκ).le
  simp only [twistAt, he, Complex.ofReal_zero, zero_smul]

/-- **The rotation at the anchors** (`prop:lumped-rotations`(i)). -/
theorem rotation_spec (hG : G.LieInput) (hs : ScaleRoom S n) (h𝒜 : ScalePoints S n 𝒜)
    (hv : ∀ y ∈ 𝒜, ∀ x, v y x ∈ G.carrier) (hr : G.IsExponentRadius rG) (hν : ν ≤ rG)
    (hg : ∀ y ∈ 𝒜, AnchorBound (g y) ν) (hc : ∀ y ∈ 𝒜, g y ∈ G.complexified) :
    (∀ x, form n 𝒜 v g x ∈ G.lieC) ∧
    (∀ y ∈ 𝒜, rotation n 𝒜 v g y = (g y)⁻¹) ∧
    (∀ x, (∀ y ∈ 𝒜, x ∉ pointBox S n y) → rotation n 𝒜 v g x = 1) ∧
    ((∀ y ∈ 𝒜, g y ∈ G.carrier) → ∀ x, rotation n 𝒜 v g x ∈ G.carrier) := by
  refine ⟨fun x ↦ (twistInterp_mem hG hv x).1 fun y hy ↦
    invExponent_mem_lieC hr ((show G.complexified ≤ G.complexified ⊔ G.carrier from le_sup_left)
      (hc y hy)) ((hg y hy).2.trans hν),
    fun y hy ↦ ?_, fun x hx ↦ ?_, fun hg' x ↦ ?_⟩
  · rw [rotation, twistGauge, form, twistInterp_apply hs h𝒜 _ hy]
    exact expU_invExponent ((hg y hy).2.trans_lt (hν.trans_lt hr.lt_one))
  · rw [rotation, twistGauge, form_eq_zero_of_notMem hs hx]
    apply Units.ext
    simp
  · apply GaugeGroup.expU_I_smul_mem
    exact (twistInterp_mem hG hv x).2 fun y hy ↦
      invExponent_mem_lie hr (hg' y hy) ((hg y hy).2.trans hν)

omit [NeZero N] in
/-- **Holomorphy of the interpolating form** (`prop:lumped-rotations`(i)). -/
theorem analyticAt_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {t₀ : E}
    {b : E → Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hb : ∀ y ∈ 𝒜, AnalyticAt ℂ (fun t ↦ (b t y : Matrix (Fin N) (Fin N) ℂ)) t₀)
    (hν : ν < 1) (h : ∀ y ∈ 𝒜, AnchorBound (b t₀ y) ν) (x : Fine) :
    AnalyticAt ℂ (fun t ↦ form n 𝒜 v (b t) x) t₀ := by
  unfold form twistInterp
  refine Finset.analyticAt_fun_sum _ fun y hy ↦ ?_
  unfold twistAt
  exact (((RelativeAverage.AdL (v y x)⁻¹).analyticAt _).comp
    (((RelativeAverage.AdL (v y y)).analyticAt _).comp
      (analyticAt_invExponent_of_analyticAt (g := b) (y := y) (hb y hy)
        ((h y hy).2.trans_lt hν)))).fun_const_smul

omit [NeZero N] in
/-- **Holomorphic dependence on the anchor matrices** (`prop:lumped-rotations`(i)). -/
theorem analyticAt_rotation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {t₀ : E}
    {b : E → Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hb : ∀ y ∈ 𝒜, AnalyticAt ℂ (fun t ↦ (b t y : Matrix (Fin N) (Fin N) ℂ)) t₀)
    (hν : ν < 1) (h : ∀ y ∈ 𝒜, AnchorBound (b t₀ y) ν) (x : Fine) :
    AnalyticAt ℂ (fun t ↦ (rotation n 𝒜 v (b t) x : Matrix (Fin N) (Fin N) ℂ)) t₀ := by
  simp only [rotation, twistGauge, expU_val]
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp
    (analyticAt_form (v := v) hb hν h x).fun_const_smul

omit [NeZero N] in
/-- Reality of the two transformed entries (`prop:lumped-rotations`(ii)). -/
theorem real_pair_rotation (h : ∀ μ x, P.Ub μ x ∈ G.carrier ∧ P.J μ x ∈ G.lie)
    {w : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier) :
    ∀ μ x, (pair P w).Ub μ x ∈ G.carrier ∧ (pair P w).J μ x ∈ G.lie :=
  fun μ x ↦ ⟨G.carrier.mul_mem (G.carrier.mul_mem (hw x) (h μ x).1) (G.carrier.inv_mem (hw _)),
    GaugeGroup.Ad_mem_lie (hw x) (h μ x).2⟩

/-- The estimates of `lem:twist-interpolation` in the units of any finer layer. -/
theorem twistSize_form {U : Config N (SequenceAverages.N0 S)}
    (hs : ScaleRoom S n) (h𝒜 : ScalePoints S n 𝒜) (hU : ∀ μ x, U μ x ∈ G.carrier)
    {A : Fine → Form1 N (SequenceAverages.N0 S)}
    (hv : ∀ y ∈ 𝒜, PointGauge G S U n y (v y) (A y))
    (h₀ : 0 ≤ ν) (hν : ν ≤ 1 / 2) (hg : ∀ y ∈ 𝒜, AnchorBound (g y) ν)
    (X : Set Torus) (Ω : ℕ → Set Torus) :
    TwistSize X Ω n U (form n 𝒜 v g) (fun _ ↦ 2 ^ 9 * ν) := by
  intro i x hx z _ _
  have hμ : 0 ≤ 2 ^ 9 * ν := by positivity
  unfold form
  rcases twistInterp_bounds hs h𝒜 hU hv (invExponent g) z with ⟨h, h', h''⟩ |
    ⟨y, hy, -, h, h', h''⟩
  · simp only [h, h', h'', norm_zero, mul_zero]
    exact ⟨hμ, fun _ _ ↦ hμ, fun _ _ _ ↦ hμ⟩
  have hb := norm_invExponent_le (hg y hy).2 hν
  refine ⟨h.trans (hb.trans (by linarith only [h₀])), fun μ _ ↦ ?_, fun μ κ _ ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_right (S.sp_mono hx.le) (norm_nonneg _)).trans
      ((h' μ).trans (by linarith only [hb, h₀]))
  · have he := pow_le_pow_left₀ (Lattices.sp_pos S.Lpos i).le (S.sp_mono hx.le) 2
    exact (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans
      ((h'' μ κ).trans (by linarith only [hb]))


section Bounds

variable {A' : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
  {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
  {l : Form0 N (SequenceAverages.N0 S)} {m : ℝ}

omit [NeZero N] in
/-- Beyond the boxes the twist vanishes on the whole neighbourhood read by the conditions. -/
theorem far_zero (hs : ScaleRoom S n) {x : Fine} (hx : S.ef x ∉ near S n 𝒜)
    {z : Fine} (hz : dist (S.ef x) (S.ef z) ≤ sp S.L S.k n) :
    form n 𝒜 v g z = 0 :=
  form_eq_zero_of_notMem hs fun y hy h ↦ hx ⟨y, hy, z, h, hz⟩

omit [NeZero N] in
theorem far_values (hs : ScaleRoom S n) {x : Fine}
    (hx : ∀ z, dist (S.ef x) (S.ef z) ≤ sp S.L S.k n → l z = 0) :
    l x = 0 ∧ (∀ μ, l (x + unit _ μ) = 0) ∧ (∀ μ, l (x - unit _ μ) = 0) ∧
      ∀ μ κ, l (x + unit _ μ + unit _ κ) = 0 := by
  have h : 2 * a0 S ≤ sp S.L S.k n := by
    rw [show sp S.L S.k n = a0 S * (S.L : ℝ) ^ n by simp only [sp, a0]; ring, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hs.big]) (a0_pos S).le
  have ha : a0 S ≤ sp S.L S.k n := by linarith only [h, a0_pos S]
  refine ⟨hx _ (by rw [dist_self]; exact (a0_pos S).le.trans ha),
    fun μ ↦ hx _ ((dist_comm _ _).trans_le ((WalkFamilies.dist_ef_add_unit x μ).trans ha)),
    fun μ ↦ hx _ ((WalkFamilies.dist_ef_sub_unit x μ).trans ha), fun μ κ ↦ hx _ ?_⟩
  rw [dist_comm]
  exact (dist_triangle _ (S.ef (x + unit _ μ)) _).trans
    ((add_le_add (WalkFamilies.dist_ef_add_unit _ κ) (WalkFamilies.dist_ef_add_unit x μ)).trans
      ((two_mul _).symm.le.trans h))

omit [NeZero N] in
theorem twistForm_far (hs : ScaleRoom S n) {x : Fine}
    (hx : ∀ z, dist (S.ef x) (S.ef z) ≤ sp S.L S.k n → l z = 0)
    (V : Config N (SequenceAverages.N0 S)) :
    (∀ μ, twistForm V l μ x = 0) ∧ ∀ μ κ, twistForm V l κ (x + unit _ μ) = 0 := by
  obtain ⟨h, h', -, h''⟩ := far_values hs hx
  have hz : ∀ (z : Fine) (μ : Fin 4), l z = 0 → l (z + unit _ μ) = 0 →
      twistForm V l μ z = 0 := by
    intro z μ h₁ h₂
    simp only [twistForm, h₁, h₂, show Ad (V μ z) 0 = 0 by simp [Ad], neg_zero,
      psi_zero_left (by simp : ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ < 1 / 4), smul_zero]
  exact ⟨fun μ ↦ hz x μ h (h' μ), fun μ κ ↦ hz _ κ (h' μ) (h'' μ κ)⟩

omit [NeZero N] in
/-- The scaled gradient is the difference of the two scaled bond variables divided by
the square of the fine spacing. -/
theorem twist_bound {U : Config N (SequenceAverages.N0 S)}
    {A : Form1 N (SequenceAverages.N0 S)} {x : Fine} {μ κ : Fin 4} {s : ℝ}
    (hs : 0 < s)
    (h : ‖Ad (U μ x) (aC S • A κ (x + unit _ μ)) - aC S • A κ x‖ ≤
      33 * ((a0 S / s) ^ 2 * m)) :
    s ^ 2 * ‖gradU (aC S) U A (μ, κ) x‖ ≤ 33 * m := by
  have ha := a0_pos S
  rw [Ad_smul, ← smul_sub, norm_real_smul ha.le] at h
  simp only [gradU, Dfw, norm_smul, norm_inv, aC, Complex.norm_real, Real.norm_of_nonneg ha.le]
  field_simp at h ⊢
  linarith only [h]

/-- The two bounds on the form of the move required by `Formed.twisted`.
A bond or plaquette outside the top layer contributes zero. -/
theorem isTwist_form (hs : ScaleRoom S P.j) (hz : near S P.j 𝒜 ⊆ P.Ω P.j)
    (hρ : ρ.IsValid N S.L) (h₁ : ρ.ρ₁ P.j ≤ 1 / 64)
    (hq : ExplicitConditions S G Q.βd P.Ω P.j P.X (ρ.factor .strict P.j) ρ.ρ₀ ρ.ρ₁
      ρ.CJ P.Ub P.J P.U A' K ψ p)
    (hl : ∀ x, l x ∈ G.lieC)
    (hfar : ∀ x, S.ef x ∉ near S P.j 𝒜 →
      ∀ z, dist (S.ef x) (S.ef z) ≤ sp S.L S.k P.j → l z = 0)
    (hm₀ : 0 ≤ m) (hm : m ≤ 1 / 2048) (h₂ : 2 ^ 9 * m ≤ ρ.ρ₂ P.j)
    (ht : ∀ Ω, TwistSize P.X Ω P.j P.U l (fun _ ↦ m)) :
    IsTwist G ρ P.j P.j P.Ω P.X P.Ub P.U l := by
  have ha := a0_pos S
  have hs₀ := Lattices.sp_pos (k := S.k) S.Lpos P.j
  have hsu : a0 S ≤ sp S.L S.k P.j := by simpa [sp, a0] using S.sp_mono (Nat.zero_le P.j)
  have htop (x : Fine) (hx : S.ef x ∈ near S P.j 𝒜) : InLayer S P.Ω P.j P.j x :=
    ⟨le_rfl, hz hx, fun h ↦ absurd h (lt_irrefl _)⟩
  have hh := hρ.factor_mem .strict (j := P.j) le_rfl
  have hd₀ := mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 16).trans hh.1) (hρ.ρ₁_nonneg P.j)
  have hd := (mul_le_of_le_one_left (hρ.ρ₁_nonneg P.j) hh.2).trans h₁
  have hm' := hm.trans (by norm_num : (1 : ℝ) / 2048 ≤ 1 / 128)
  have hr₂ : 0 ≤ ρ.ρ₂ P.j := (mul_nonneg (by norm_num) hm₀).trans h₂
  have ht' (x : Fine) (hx : x ∈ fineSet S P.X) :=
    ht (fun _ ↦ univ) P.j x ⟨le_rfl, trivial, fun h ↦ absurd h (lt_irrefl _)⟩ x hx
      (by rw [dist_self]; exact hs₀.le)
  have hb {x : Fine} {μ} (h : x ∈ bondsOf (fineSet S P.X) μ) :
      TwistSizeAt P.U l (sp S.L S.k P.j) m μ x :=
    ⟨(ht' x h.1).1, (ht' x h.1).2.1 μ h⟩
  refine ⟨hl, ?_, ?_, ?_⟩
  · intro i x hx z hz' hd'
    obtain ⟨h, h', h''⟩ := ht P.Ω i x hx z hz' hd'
    exact ⟨h.trans hm, fun μ hμ ↦ (h' μ hμ).trans hm, fun μ κ hμ ↦ (h'' μ κ hμ).trans hm⟩
  · rw [mul_comm, ← le_div_iff₀ hs₀, sup1On, supOn_le_iff (div_nonneg hr₂ hs₀.le)]
    rintro ⟨μ,x⟩ h
    change x ∈ bondsOf (fineSet S P.X) μ at h
    rw [le_div_iff₀ hs₀]
    by_cases hx : S.ef x ∈ near S P.j 𝒜
    · have e := norm_twistForm_le hsu hd₀ hd hm₀ hm' (hq.rep μ x h)
        (hq.form_sup P.j x (htop x hx) μ h) (hb h)
      rw [norm_real_smul ha.le] at e
      field_simp at e
      linarith only [e, h₂, hm₀]
    · simpa only [(twistForm_far hs (hfar x hx) P.Ub).1 μ, norm_zero, zero_mul] using hr₂
  · rw [mul_comm, ← le_div_iff₀ (sq_pos_of_pos hs₀), supGradOn,
      supOn_le_iff (div_nonneg hr₂ (sq_nonneg _))]
    rintro ⟨μ,κ,x⟩ h
    change PlaqIn (fineSet S P.X) μ κ x at h
    rw [le_div_iff₀ (sq_pos_of_pos hs₀), mul_comm]
    by_cases hx : S.ef x ∈ near S P.j 𝒜
    · have hb₁ : x ∈ bondsOf (fineSet S P.X) κ := ⟨h.1, h.2.2.1⟩
      have hb₂ : x + unit _ μ ∈ bondsOf (fineSet S P.X) κ := ⟨h.2.1, h.2.2.2⟩
      have e := norm_grad_twistForm_le (G := G) hq.real_mem hsu hd₀ hd hm₀ hm'
        (hq.rep κ x hb₁) (hq.rep κ _ hb₂) (hq.form_sup P.j x (htop x hx) κ hb₁)
        (hq.form_grad P.j x (htop x hx) μ κ h) (hb hb₁) ((ht' x h.1).2.1 μ ⟨h.1, h.2.1⟩)
        (hb hb₂) ((ht' x h.1).2.2 μ κ h)
      exact (twist_bound hs₀ e).trans (by linarith only [hm₀, h₂])
    · obtain ⟨e, e'⟩ := twistForm_far hs (hfar x hx) P.Ub
      simpa [gradU, Dfw, e, e', Ad] using hr₂

omit [NeZero N] in
theorem twistGauge_far {x : Fine} (h : l x = 0) : twistGauge l x = 1 := by
  apply Units.ext
  simp [twistGauge, h]

omit [NeZero N] in
theorem holder_dist {x z : Fine} {i : ℕ} (hi : i ≤ n) (hd : Blocks.d1 x z ≤ S.L ^ i) :
    dist (S.ef x) (S.ef z) ≤ sp S.L S.k n := by
  refine le_trans ?_ (S.sp_mono hi)
  rw [WalkFamilies.dist_ef_le_dinf, show sp S.L S.k i = a0 S * (S.L : ℝ) ^ i by
    simp only [sp, a0]; ring, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (a0_pos S).le
  exact_mod_cast (Blocks.dinf_le_d1 x z).trans hd

/-- Away from the boxes the move adds zero to the original form, including at the far end
of a bond. -/
theorem far_movedForm (hρ : ρ.IsValid N S.L) (h₁ : ∀ i, ρ.ρ₁ i ≤ 1 / 64)
    (hzero : P.Ω 0 = univ)
    (hq : ExplicitConditions S G Q.βd P.Ω P.j P.X (ρ.factor .strict P.j) ρ.ρ₀ ρ.ρ₁
      ρ.CJ P.Ub P.J P.U A' K ψ p)
    {x : Fine} {μ : Fin 4} (hb : x ∈ bondsOf (fineSet S P.X) μ)
    (he : twistForm P.Ub l μ x = 0) :
    RetainedSmallField.movedForm S (twistForm P.Ub l) A' μ x = A' μ x := by
  obtain ⟨i, hx, -⟩ := exists_inLayer hzero P.j x
  have hsu : a0 S ≤ sp S.L S.k i := by simpa [sp, a0] using S.sp_mono (Nat.zero_le i)
  have h : ‖aC S • A' μ x‖ < 1 / 4 := by
    rw [norm_real_smul (a0_pos S).le]
    refine ((mul_le_mul_of_nonneg_right hsu (norm_nonneg _)).trans
      (hq.form_sup i x hx μ hb)).trans_lt ?_
    exact ((mul_le_of_le_one_left (hρ.ρ₁_nonneg i) (hρ.factor_mem .strict hx.le).2).trans
      (h₁ i)).trans_lt (by norm_num)
  have ha : aC S ≠ 0 := Complex.ofReal_ne_zero.2 (a0_pos S).ne'
  rw [RetainedSmallField.movedForm, he, smul_zero, psi_zero_left h, inv_smul_smul₀ ha]

omit [NeZero N] in
theorem twistRest_far (hs : ScaleRoom S n) {x : Fine}
    (hx : ∀ z, dist (S.ef x) (S.ef z) ≤ sp S.L S.k n → l z = 0)
    {μ : Fin 4} (he : P.J μ x = Ds2 (aC S) P.U K μ x + D0 (aC S) P.U ψ μ x + p μ x) :
    twistRest P.U l P.J K ψ μ x = p μ x := by
  obtain ⟨h, h', h'', -⟩ := far_values hs hx
  have h₁ (κ) := twistGauge_far (h' κ)
  have h₂ (κ) := twistGauge_far (h'' κ)
  simp only [twistRest, twistGauge_far h, Ad_one, he, Ds2, Dbw, D0, Dfw, h₁, h₂]
  abel

omit [NeZero N] in
/-- The top layer estimates with the room of `prop:lumped-rotations`(ii). -/
theorem top_bounds (hρ : ρ.IsValid N S.L) (h₁ : ρ.ρ₁ n ≤ 1 / 64)
    (hpos : 0 < ρ.ρ₁ n) (h₀ : 0 ≤ ν) :
    (1 + 2 ^ 9 * (2 ^ 9 * ν)) * (factor ρ n ν n * ρ.ρ₀ n) ≤ ρ.θ * ρ.ρ₀ n ∧
    factor ρ n ν n * ρ.ρ₁ n + 2 ^ 9 * (2 ^ 9 * ν) ≤ ρ.θ * ρ.ρ₁ n := by
  have he : 2 ^ 9 * (2 ^ 9 * ν) ≤ margin ρ n ν * ρ.ρ₁ n := by
    rw [margin, div_mul_cancel₀ _ hpos.ne']
    linarith only [h₀]
  have hn : 0 ≤ margin ρ n ν := div_nonneg (by positivity) hpos.le
  have hb : 2 ^ 9 * (2 ^ 9 * ν) ≤ margin ρ n ν :=
    he.trans (mul_le_of_le_one_right hn (h₁.trans (by norm_num)))
  simp only [factor, ite_true]
  constructor
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hρ.ρ₀_nonneg n)
    have h := mul_le_of_le_one_right (by positivity : 0 ≤ 2 ^ 9 * (2 ^ 9 * ν))
      (show ρ.θ - margin ρ n ν ≤ 1 by linarith only [hn, hρ.lt_one])
    linarith only [h, hb]
  · rw [sub_mul]
    linarith only [he]

open SpaceStability MovedPlaquette

/-- The local room of `prop:lumped-rotations`(ii). These are precisely the bounds of
(E1), (E3) and (E4) based at sites within one spacing of the anchor boxes. -/
structure Room (Q : PairSetting hG S) (ρ : StepRadii) (P : PairData S N) (𝒜 : Finset Fine)
    (b : ℝ) (A' : Form1 N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) : Prop where
  plaq_real : ∀ x : Fine, S.ef x ∈ near S P.j 𝒜 →
    ∀ μ ν, μ ≠ ν → PlaqIn (fineSet S P.X) μ ν x →
    hs ((plaq P.U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      (ρ.θ - margin ρ P.j b) * ρ.ρ₀ P.j * (a0 S / sp S.L S.k P.j) ^ 2
  plaq_pair : ∀ x : Fine, S.ef x ∈ near S P.j 𝒜 →
    ∀ μ ν, μ ≠ ν → PlaqIn (fineSet S P.X) μ ν x →
    hs ((plaq P.Ub μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      (ρ.θ - margin ρ P.j b) * ρ.ρ₀ P.j * (a0 S / sp S.L S.k P.j) ^ 2
  form_sup : ∀ x : Fine, S.ef x ∈ near S P.j 𝒜 →
    ∀ μ, x ∈ bondsOf (fineSet S P.X) μ → sp S.L S.k P.j * ‖A' μ x‖ ≤
      (ρ.θ - margin ρ P.j b) * ρ.ρ₁ P.j
  form_grad : ∀ x : Fine, S.ef x ∈ near S P.j 𝒜 →
    ∀ μ ν, PlaqIn (fineSet S P.X) μ ν x →
    sp S.L S.k P.j ^ 2 * ‖Transports.gradU (aC S) P.U A' (μ, ν) x‖ ≤
      (ρ.θ - margin ρ P.j b) * ρ.ρ₁ P.j
  K_sup : ∀ x : Fine, S.ef x ∈ near S P.j 𝒜 →
    ∀ μ ν, μ ≠ ν → PlaqIn (fineSet S P.X) μ ν x →
    sp S.L S.k P.j ^ 2 * ‖K μ ν x‖ ≤
      (ρ.θ - margin ρ P.j b) * (ρ.ρ₀ P.j / ρ.CJ)
  K_holder : ∀ x : Fine, S.ef x ∈ near S P.j 𝒜 →
    ∀ μ ν x' γ, μ ≠ ν →
    pairBox S (squareOffsets μ ν) (squareOffsets_nonempty μ ν) x x' ⊆ P.X →
      x ≠ x' → Blocks.d1 x x' ≤ S.L ^ P.j →
      Transports.IsShortest x x' γ → sp S.L S.k P.j ^ 2 *
        (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ P.j) ^ (-Q.βd) *
          ‖Ad (P.U.hol γ) (K μ ν x') - K μ ν x‖) ≤
      (ρ.θ - margin ρ P.j b) * (ρ.ρ₀ P.j / ρ.CJ)
  ψ_sup : ∀ x : Fine, S.ef x ∈ near S P.j 𝒜 →
    x ∈ fineSet S P.X → sp S.L S.k P.j ^ 2 * ‖ψ x‖ ≤
      (ρ.θ - margin ρ P.j b) * (ρ.ρ₀ P.j / ρ.CJ)
  ψ_holder : ∀ x : Fine, S.ef x ∈ near S P.j 𝒜 →
    ∀ x' γ, pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ P.X → x ≠ x' →
    Blocks.d1 x x' ≤ S.L ^ P.j → Transports.IsShortest x x' γ → sp S.L S.k P.j ^ 2 *
      (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ P.j) ^ (-Q.βd) *
          ‖Ad (P.U.hol γ) (ψ x') - ψ x‖) ≤
      (ρ.θ - margin ρ P.j b) * (ρ.ρ₀ P.j / ρ.CJ)
  p_sup : ∀ x : Fine, S.ef x ∈ near S P.j 𝒜 →
    ∀ μ, IsInteriorBond S (fineSet S P.X) μ x →
    sp S.L S.k P.j ^ 3 * ‖p μ x‖ ≤
      (ρ.θ - margin ρ P.j b) * (ρ.ρ₀ P.j / ρ.CJ)

/-- The restriction to the smaller top domain needs the improved estimates only there.
All lower layers follow by `ExplicitConditions.restrict_scale`. -/
theorem Room.explicit (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L)
    (hb : IsBelow r.P P.j P.Ω P.X)
    (hq : ExplicitConditions S G Q.βd P.Ω P.j P.X (ρ.factor .strict P.j) ρ.ρ₀ ρ.ρ₁
      ρ.CJ P.Ub P.J P.U A' K ψ p)
    (hr : Room Q ρ P 𝒜 ν A' K ψ p) :
    ExplicitConditions S G Q.βd (layers P 𝒜) P.j P.X (factor ρ P.j ν) ρ.ρ₀ ρ.ρ₁
      ρ.CJ P.Ub P.J P.U A' K ψ p := by
  have hsub (i) (_ : i ≤ P.j) : layers P 𝒜 i ⊆ P.Ω i := by
    unfold layers
    split_ifs
    · exact inter_subset_left
    · exact subset_rfl
  have h := hq.restrict_scale hL Q.βd_pos.le hρ le_rfl hb.zero hb.anti hsub subset_rfl
  rw [lowerSize, ite_eq_right (lt_irrefl _)] at h
  have hnear {x} (hx : InLayer S (layers P 𝒜) P.j P.j x) : S.ef x ∈ near S P.j 𝒜 := by
    have h' := hx.mem
    rw [layers, ite_eq_left rfl] at h'
    exact h'.2
  refine ⟨h.rep, h.real_mem, h.pair_mem, h.form_mem, ?_, ?_, ?_, ?_, h.K_mem, h.ψ_mem,
    h.p_mem, h.K_skew, h.second, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro i x hx
    rw [factor, min_eq_left hx.le]
    split_ifs with hi
  · subst i
    exact hr.plaq_real x (hnear hx)
  · exact h.plaq_real i x hx
  · subst i
    exact hr.plaq_pair x (hnear hx)
  · exact h.plaq_pair i x hx
  · subst i
    exact hr.form_sup x (hnear hx)
  · exact h.form_sup i x hx
  · subst i
    exact hr.form_grad x (hnear hx)
  · exact h.form_grad i x hx
  · subst i
    exact hr.K_sup x (hnear hx)
  · exact h.K_sup i x hx
  · subst i
    exact hr.K_holder x (hnear hx)
  · exact h.K_holder i x hx
  · subst i
    exact hr.ψ_sup x (hnear hx)
  · exact h.ψ_sup i x hx
  · subst i
    exact hr.ψ_holder x (hnear hx)
  · exact h.ψ_holder i x hx
  · subst i
    exact hr.p_sup x (hnear hx)
  · exact h.p_sup i x hx

/-- The explicit conditions for the rotation. On the top layer near the boxes use
`lem:membership-twist`. Elsewhere all variables read by a condition are unchanged. -/
theorem explicit_rotation (hComplex : G.carrier ≤ G.complexified)
    (hρ : ρ.IsValid N S.L) (h₁ : ∀ i, ρ.ρ₁ i ≤ 1 / 64) (hpos : 0 < ρ.ρ₁ P.j)
    (hk : P.j ≤ S.k) (hN : 8 < SequenceAverages.N0 S) {k : ℕ}
    (hX : IsCubeUnion S (((2 * k + 1 : ℕ) : ℝ) * a0 S) P.X)
    (hb : IsBelow r.P P.j P.Ω P.X)
    (hs : ScaleRoom S P.j) (hz : near S P.j 𝒜 ⊆ P.Ω P.j)
    (h₀ : 0 ≤ ν) (hm : 2 ^ 9 * ν ≤ 1 / 2048) (hd : margin ρ P.j ν ≤ ρ.θ)
    (hq : ExplicitConditions S G Q.βd P.Ω P.j P.X (ρ.factor .strict P.j) ρ.ρ₀ ρ.ρ₁
      ρ.CJ P.Ub P.J P.U A' K ψ p)
    (hroom : ExplicitConditions S G Q.βd (layers P 𝒜) P.j P.X (factor ρ P.j ν) ρ.ρ₀ ρ.ρ₁
      ρ.CJ P.Ub P.J P.U A' K ψ p)
    (hl : ∀ x, l x ∈ G.lieC)
    (hfar : ∀ x, S.ef x ∉ near S P.j 𝒜 →
      ∀ z, dist (S.ef x) (S.ef z) ≤ sp S.L S.k P.j → l z = 0)
    (ht : TwistSize P.X (layers P 𝒜) P.j P.U l (fun _ ↦ 2 ^ 9 * ν)) :
    ExplicitConditions S G Q.βd P.Ω P.j P.X (ρ.factor .strict P.j) ρ.ρ₀ ρ.ρ₁ ρ.CJ
      (P.Ub.gauge (twistGauge l)) (fun μ x ↦ Ad (twistGauge l x) (P.J μ x)) P.U
      (RetainedSmallField.movedForm S (twistForm P.Ub l) A')
      (fun μ κ x ↦ Ad (twistGauge l x) (K μ κ x)) (fun x ↦ Ad (twistGauge l x) (ψ x))
      (twistRest P.U l P.J K ψ) := by
  have hj : 0 ≠ P.j := by
    intro he
    have h := hs.big
    rw [← he, pow_zero] at h
    norm_num at h
  have hzero : layers P 𝒜 0 = univ := by rw [layers, ite_eq_right hj, hb.zero]
  have hd' (i : ℕ) : 0 ≤ factor ρ P.j ν i ∧ factor ρ P.j ν i ≤ 1 := by
    unfold factor
    split_ifs
    · have hn : 0 ≤ margin ρ P.j ν := div_nonneg (by positivity) hpos.le
      exact ⟨sub_nonneg.2 hd, (sub_le_self _ hn).trans hρ.lt_one.le⟩
    · have h := hρ.factor_mem .strict (min_le_right i P.j)
      exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 16).trans h.1, h.2⟩
  have hcj : 0 < ρ.CJ := zero_lt_one.trans_le hρ.one_le_CJ
  have hh := explicitConditions_twist hG hComplex hX hN Q.βd_pos.le Q.βd_lt_one.le hzero hk
    (fun i ↦ (hd' i).1) (fun i ↦ (hd' i).2) hρ.ρ₀_nonneg hρ.ρ₁_nonneg h₁ hcj hroom hl
    (m := fun _ ↦ 2 ^ 9 * ν) (fun _ ↦ by positivity) (fun _ ↦ hm) ht
  have ht₀ {i x} (hx : InLayer S P.Ω P.j i x) (hz' : S.ef x ∈ near S P.j 𝒜) :
      InLayer S (layers P 𝒜) P.j i x ∧ i = P.j := by
    have htop : InLayer S P.Ω P.j P.j x :=
      ⟨le_rfl, hz hz', fun h ↦ absurd h (lt_irrefl _)⟩
    have e := hx.le.antisymm (inLayer_le le_rfl hb.anti (fun _ _ ↦ subset_rfl) htop hx)
    subst i
    exact ⟨⟨le_rfl, by rw [layers, ite_eq_left rfl]; exact ⟨hz hz', hz'⟩,
      fun h ↦ absurd h (lt_irrefl _)⟩, rfl⟩
  have hbounds := top_bounds hρ (h₁ P.j) hpos h₀
  have he : ρ.factor .strict P.j P.j = ρ.θ := by
    rw [StepRadii.factor, layerFactor_self, mul_one]
  have h₀' := hbounds.1
  have h₁' := hbounds.2
  rw [← he] at h₀' h₁'
  have hJ := div_le_div_of_nonneg_right h₀' hcj.le
  rw [mul_div_assoc (ρ.factor .strict P.j P.j)] at hJ
  have hw {x : Fine} (hx : S.ef x ∉ near S P.j 𝒜) : twistGauge l x = 1 :=
    twistGauge_far (far_values hs (hfar x hx)).1
  refine ⟨hh.rep, hh.real_mem, hh.pair_mem, hh.form_mem, hq.plaq_real, ?_, ?_, ?_, hh.K_mem,
    hh.ψ_mem, hh.p_mem, hh.K_skew, hh.second, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x hx μ κ hne hP
    by_cases h : S.ef x ∈ near S P.j 𝒜
    · obtain ⟨hy, rfl⟩ := ht₀ hx h
      refine (hh.plaq_pair _ x hy μ κ hne hP).trans ?_
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right h₀' (sq_nonneg _)
    · rw [plaq_gauge, hw h, one_mul, inv_one, mul_one]
      exact hq.plaq_pair i x hx μ κ hne hP
  · intro i x hx μ hB
    by_cases h : S.ef x ∈ near S P.j 𝒜
    · obtain ⟨hy, rfl⟩ := ht₀ hx h
      exact (hh.form_sup _ x hy μ hB).trans ((one_mul _).le.trans h₁')
    · rw [far_movedForm hρ h₁ hb.zero hq hB ((twistForm_far hs (hfar x h) P.Ub).1 μ)]
      exact hq.form_sup i x hx μ hB
  · intro i x hx μ κ hP
    by_cases h : S.ef x ∈ near S P.j 𝒜
    · obtain ⟨hy, rfl⟩ := ht₀ hx h
      exact (hh.form_grad _ x hy μ κ hP).trans ((one_mul _).le.trans h₁')
    · obtain ⟨e,e'⟩ := twistForm_far hs (hfar x h) P.Ub
      simp only [gradU, Dfw, far_movedForm hρ h₁ hb.zero hq ⟨hP.1, hP.2.2.1⟩ (e κ),
        far_movedForm hρ h₁ hb.zero hq ⟨hP.2.1, hP.2.2.2⟩ (e' μ κ)]
      exact hq.form_grad i x hx μ κ hP
  · intro i x hx μ κ hne hP
    by_cases h : S.ef x ∈ near S P.j 𝒜
    · obtain ⟨hy, rfl⟩ := ht₀ hx h
      exact (hh.K_sup _ x hy μ κ hne hP).trans ((one_mul _).le.trans hJ)
    · rw [hw h, Ad_one]
      exact hq.K_sup i x hx μ κ hne hP
  · intro i x hx μ κ z γ hne hbox hne' hd' hγ
    by_cases h : S.ef x ∈ near S P.j 𝒜
    · obtain ⟨hy, rfl⟩ := ht₀ hx h
      exact (hh.K_holder _ x hy μ κ z γ hne hbox hne' hd' hγ).trans ((one_mul _).le.trans hJ)
    · rw [hw h, twistGauge_far (hfar x h z (holder_dist hx.le hd')), Ad_one, Ad_one]
      exact hq.K_holder i x hx μ κ z γ hne hbox hne' hd' hγ
  · intro i x hx hx'
    by_cases h : S.ef x ∈ near S P.j 𝒜
    · obtain ⟨hy, rfl⟩ := ht₀ hx h
      exact (hh.ψ_sup _ x hy hx').trans ((one_mul _).le.trans hJ)
    · rw [hw h, Ad_one]
      exact hq.ψ_sup i x hx hx'
  · intro i x hx z γ hbox hne hd' hγ
    by_cases h : S.ef x ∈ near S P.j 𝒜
    · obtain ⟨hy, rfl⟩ := ht₀ hx h
      exact (hh.ψ_holder _ x hy z γ hbox hne hd' hγ).trans ((one_mul _).le.trans hJ)
    · rw [hw h, twistGauge_far (hfar x h z (holder_dist hx.le hd')), Ad_one, Ad_one]
      exact hq.ψ_holder i x hx z γ hbox hne hd' hγ
  · intro i x hx μ hI
    by_cases h : S.ef x ∈ near S P.j 𝒜
    · obtain ⟨hy, rfl⟩ := ht₀ hx h
      exact (hh.p_sup _ x hy μ hI).trans ((one_mul _).le.trans hJ)
    · rw [twistRest_far hs (hfar x h) (hq.second μ x hI)]
      exact hq.p_sup i x hx μ hI

end Bounds

omit [NeZero N] in
/-- The scale of the component leaves room for the interpolation boxes and their
neighbours (`lem:twist-interpolation`). -/
theorem scaleRoom_of_order (hL : 28 ≤ S.L) (hn : 1 ≤ n) (hk : n ≤ S.k) :
    ScaleRoom S n := by
  have h : (28 : ℝ) ≤ (S.L : ℝ) ^ n := by
    have hpow : S.L ≤ S.L ^ n := by simpa only [pow_one] using Nat.pow_le_pow_right S.Lpos hn
    exact_mod_cast hL.trans hpow
  have h' : (2 : ℝ) * (S.L : ℝ) ^ n ≤ SequenceAverages.N0 S := by
    rw [SequenceAverages.N0_eq]
    exact_mod_cast Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right S.Lpos
      (hk.trans (Nat.le_add_left S.k S.mT)))
  exact ⟨by linarith only [h], by linarith only [h, h']⟩

/-- The radius of the anchors suffices for both estimates on the form and for the loss
in the explicit conditions (`prop:lumped-rotations`(ii)). The interpolation estimate
uses `2⁸` for the second differences and the twist estimate uses `2⁹`. Their product
fits within the constants of the Core. -/
theorem rotation_numbers (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) (hpos : 0 < ρ.ρ₁ n)
    (h₀ : 0 ≤ ν) (hν : ν ≤ ((S.L : ℝ) ^ 2 * 2 ^ 14 * 2 ^ 7)⁻¹ * ρ.ρ₂ n) :
    (∀ i, ρ.ρ₁ i ≤ 1 / 64) ∧ 2 ^ 9 * ν ≤ 1 / 2048 ∧
      2 ^ 9 * (2 ^ 9 * ν) ≤ ρ.ρ₂ n ∧ margin ρ n ν ≤ ρ.θ := by
  have hL' : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  have hL₂ : (28 : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) hL' _
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have h₁ (i : ℕ) : ρ.ρ₁ i ≤ 1 / 64 := by
    have h := add_nonneg (hρ.ρ₀_nonneg i) (hρ.ρ₁_nonneg i)
    exact (le_add_of_nonneg_left (hρ.ρ₀_nonneg i)).trans
      ((le_mul_of_one_le_left h (by linarith only [hL₂])).trans
        ((hρ.small i).trans (one_div_le_one_div_of_le (by norm_num)
          (by linarith only [Real.one_le_sqrt.2 hN]))))
  have hm : 2 * 2 ^ 14 * 2 ^ 7 * ν ≤ ρ.ρ₂ n := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at hν
    exact (mul_le_mul_of_nonneg_right (by linarith only [hL₂] :
      (2 : ℝ) * 2 ^ 14 * 2 ^ 7 ≤ S.L ^ 2 * 2 ^ 14 * 2 ^ 7) h₀).trans (by
        rw [mul_comm]; exact hν)
  have hc : ρ.c * ρ.Cα ≤ ρ.θ := by
    have h := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ (13 + 3 * (1024 * N)) * ρ.CJ from
        one_le_mul_of_one_le_of_one_le (by linarith only [hN]) hρ.one_le_CJ)
      (mul_nonneg (zero_le_one.trans hρ.one_le_Cα) hρ.c_nonneg)
    have h' := mul_le_mul_of_nonneg_left hρ.β_le
      ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hρ.half_le)
    linarith only [h, h', hρ.half_le, hρ.step]
  have h₂ : ρ.ρ₂ n ≤ ρ.θ * ρ.ρ₁ n := by
    refine (mul_le_mul_of_nonneg_left (hρ.ρ₀_le n) hρ.c_nonneg).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc hpos.le
  have h₃ := (mul_le_of_le_one_left hpos.le hρ.lt_one.le).trans (h₁ n)
  exact ⟨h₁, by linarith only [hm, h₂, h₃], by linarith only [hm, h₀],
    (div_le_iff₀ hpos).2 (hm.trans h₂)⟩

/-- **The rotated pair is twisted over its parent, with the same real point**
(`prop:lumped-rotations`(ii), `def:evaluation-pairs`(v)). The room is measured with the
same representatives as the explicit conditions of the parent. -/
theorem inSet_rotation (hL : 28 ≤ S.L) (hComplex : G.carrier ≤ G.complexified)
    (hρ : ρ.IsValid N S.L) (hpos : 0 < ρ.ρ₁ P.j)
    (hj : 1 ≤ P.j) (hk : P.j ≤ S.k) {k : ℕ}
    (hX : IsCubeUnion S (((2 * k + 1 : ℕ) : ℝ) * a0 S) P.X)
    (hP : Formed.InSet Q ρ 𝓡 .strict r false P R)
    (h𝒜 : ScalePoints S P.j 𝒜)
    (hz : near S P.j 𝒜 ⊆ P.Ω P.j)
    {A : Fine → Form1 N (SequenceAverages.N0 S)}
    (hv : ∀ y ∈ 𝒜, PointGauge G S P.U P.j y (v y) (A y))
    (hr : G.IsExponentRadius rG) (hν : ν ≤ rG) (h₀ : 0 ≤ ν)
    (hanchor : ν ≤ ((S.L : ℝ) ^ 2 * 2 ^ 14 * 2 ^ 7)⁻¹ * ρ.ρ₂ P.j)
    (hg : ∀ y ∈ 𝒜, AnchorBound (g y) ν) (hc : ∀ y ∈ 𝒜, g y ∈ G.complexified)
    {A' : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (hq : ExplicitConditions S G Q.βd P.Ω P.j P.X (ρ.factor .strict P.j) ρ.ρ₀ ρ.ρ₁
      ρ.CJ P.Ub P.J P.U A' K ψ p)
    (hroom : Room Q ρ P 𝒜 ν A' K ψ p) :
    Formed.InSet Q ρ 𝓡 .strict r true (pair P (rotation P.j 𝒜 v g)) R := by
  have hs := scaleRoom_of_order hL hj hk
  have hN : 8 < SequenceAverages.N0 S := by
    exact_mod_cast (show (8 : ℝ) < SequenceAverages.N0 S by linarith only [hs.big, hs.torus])
  obtain ⟨h₁, hm, h₂, hd⟩ := rotation_numbers hL hρ hpos h₀ hanchor
  have hb := hP.formed.shape.2.1
  have he : R.restrict P.j P.Ω P.X = R := by
    rcases hP.formed.shape.2.2.2 with e | e <;> rw [e] <;> rfl
  have hl := (rotation_spec hG hs h𝒜 (fun y hy ↦ (hv y hy).hv) hr hν hg hc).1
  have hfar (x : Fine) (hx : S.ef x ∉ near S P.j 𝒜) (z : Fine)
      (hd' : dist (S.ef x) (S.ef z) ≤ sp S.L S.k P.j) : form P.j 𝒜 v g z = 0 :=
    far_zero hs hx hd'
  have ht := twistSize_form hs h𝒜 hq.real_mem hv h₀ (hν.trans hr.le_half) hg P.X
  have hi := isTwist_form hs hz hρ (h₁ P.j) hq hl hfar (by positivity) hm h₂ ht
  have hq' := explicit_rotation hComplex hρ h₁ hpos hk hN hX hb hs hz h₀ hm hd hq
    (hroom.explicit hL hρ hb hq) hl
    hfar (ht _)
  let l := form P.j 𝒜 v g
  have hex : (pair P (twistGauge l)).IsExplicit Q ρ .strict :=
    ⟨hP.explicit.1, RetainedSmallField.movedForm S (twistForm P.Ub l) A',
      (fun μ κ x ↦ Ad (twistGauge l x) (K μ κ x)), (fun x ↦ Ad (twistGauge l x) (ψ x)),
      twistRest P.U l P.J K ψ, hq'⟩
  have hf := Formed.twisted (l := l) (j := P.j) (Ω := P.Ω) (X := P.X) hP.formed
    (hP.explicit.mono hρ (.inr rfl) hb.zero hb.anti)
    (hP.base.large hρ hb.zero hb.anti)
    ⟨le_rfl, hb.zero, hb.anti, fun _ _ ↦ subset_rfl, subset_rfl⟩ hi
  rw [he] at hf
  exact ⟨hf, hex, hP.base⟩

/-- Extend anchor data by the identity for the interpolation. -/
def extendAnchors (g : 𝒜 → (Matrix (Fin N) (Fin N) ℂ)ˣ) (x : Fine) :
    (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  if h : x ∈ 𝒜 then g ⟨x, h⟩ else 1

omit [NeZero N] in
theorem extendAnchors_apply (g : 𝒜 → (Matrix (Fin N) (Fin N) ℂ)ˣ) {y : Fine} (hy : y ∈ 𝒜) :
    extendAnchors g y = g ⟨y, hy⟩ := dite_eq_left hy

omit [NeZero N] in
/-- **Holomorphy for a function defined just on the anchors** (`prop:lumped-rotations`(i)). -/
theorem analyticAt_rotation_at_anchors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {b : E → 𝒜 → (Matrix (Fin N) (Fin N) ℂ)ˣ} {t₀ : E}
    (hb : ∀ y, AnalyticAt ℂ (fun t ↦ (b t y : Matrix (Fin N) (Fin N) ℂ)) t₀)
    (hν : ν < 1) (h : ∀ y, AnchorBound (b t₀ y) ν) (x : Fine) :
    AnalyticAt ℂ (fun t ↦ (rotation n 𝒜 v (extendAnchors (b t)) x :
      Matrix (Fin N) (Fin N) ℂ)) t₀ := by
  refine analyticAt_rotation (b := fun t ↦ extendAnchors (b t)) ?_ hν ?_ x
  · intro y hy
    simp only [extendAnchors_apply _ hy]
    exact hb _
  · intro y hy
    rw [extendAnchors_apply _ hy]
    exact h _

/-- **The rotation and its twisted pair** (`prop:lumped-rotations`(i), (ii)).
Choose the point gauges once, before choosing the function on the anchors. The geometric
inclusion is the one used in the proof of `lem:component-hypotheses`(i). -/
theorem exists_inSet_rotation (hL : 28 ≤ S.L) (hComplex : G.carrier ≤ G.complexified)
    (hρ : ρ.IsValid N S.L) (hpos : 0 < ρ.ρ₁ P.j)
    (hj : 1 ≤ P.j) (hk : P.j ≤ S.k) {k : ℕ}
    (hX : IsCubeUnion S (((2 * k + 1 : ℕ) : ℝ) * a0 S) P.X)
    (hP : Formed.InSet Q ρ 𝓡 .strict r false P R)
    (h𝒜 : ScalePoints S P.j 𝒜)
    (hgeo : ∀ y ∈ 𝒜, ∀ z, dist z (S.ef y) ≤ 10 * (S.L : ℝ) ^ S.mM * sp S.L S.k P.j →
      z ∈ P.X ∩ P.Ω P.j)
    (hsmall : 10 * (S.L : ℝ) ^ S.mM * Q.Br * ρ.ρ₀ P.j ≤ 1)
    (hr : G.IsExponentRadius rG)
    (hchart : ((S.L : ℝ) ^ 2 * 2 ^ 14 * 2 ^ 7)⁻¹ * ρ.ρ₂ P.j ≤ rG)
    (h₀ : 0 ≤ ν) (hanchor : ν ≤ ((S.L : ℝ) ^ 2 * 2 ^ 14 * 2 ^ 7)⁻¹ * ρ.ρ₂ P.j)
    {A' : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (hq : ExplicitConditions S G Q.βd P.Ω P.j P.X (ρ.factor .strict P.j) ρ.ρ₀ ρ.ρ₁
      ρ.CJ P.Ub P.J P.U A' K ψ p)
    (hroom : Room Q ρ P 𝒜 ν A' K ψ p) :
    ∃ v : Fine → Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      ∀ g : 𝒜 → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y, AnchorBound (g y) ν) →
      (∀ y, g y ∈ G.complexified) →
      let l := form P.j 𝒜 v (extendAnchors g)
      let w := twistGauge l
      (∀ x, l x ∈ G.lieC) ∧ (∀ y : 𝒜, l y = invExponent g y) ∧
      (∀ y : 𝒜, w y = (g y)⁻¹) ∧ (∀ x, (∀ y ∈ 𝒜, x ∉ pointBox S P.j y) → w x = 1) ∧
      (∀ x, w x ∈ G.complexified) ∧
      ((∀ y, g y ∈ G.carrier) → (∀ x, l x ∈ G.lie) ∧ (∀ x, w x ∈ G.carrier) ∧
        ((∀ μ x, P.Ub μ x ∈ G.carrier ∧ P.J μ x ∈ G.lie) →
          ∀ μ x, (pair P w).Ub μ x ∈ G.carrier ∧ (pair P w).J μ x ∈ G.lie)) ∧
      Formed.InSet Q ρ 𝓡 .strict r true (pair P w) R := by
  have hs := scaleRoom_of_order hL hj hk
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hb : 10 * (S.L : ℝ) ^ S.mM * Q.Br * (ρ.θ * ρ.ρ₀ P.j) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hρ.ρ₀_nonneg _) hρ.lt_one.le)
      (mul_nonneg (by positivity) (zero_le_one.trans Q.one_le_Br))).trans hsmall
  have hgauge (y : Fine) (hy : y ∈ 𝒜) : ∃ w B, PointGauge G S P.U P.j y w B := by
    refine exists_pointGauge hP.explicit hs hb fun x hx ↦ hgeo y hy _ ?_
    rw [WalkFamilies.dist_ef_le_dinf, sp, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (a0_pos S).le
    rw [mul_assoc, ← pow_add]
    exact_mod_cast hx
  choose! w A hw using hgauge
  have hz : near S P.j 𝒜 ⊆ P.Ω P.j := by
    rintro x ⟨y,hy,z,hz,hxz⟩
    apply (hgeo y hy x _).2
    have hd := mem_siteBox.1 (pointBox_subset hz)
    have he : dist (S.ef z) (S.ef y) ≤ sp S.L S.k P.j := by
      rw [WalkFamilies.dist_ef_le_dinf, sp]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd.trans (Nat.div_le_self _ _))
        (a0_pos S).le
    refine (dist_triangle _ (S.ef z) _).trans ((add_le_add hxz he).trans ?_)
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [one_le_pow₀ hL₁ (n := S.mM)])
      (Lattices.sp_pos S.Lpos _).le
  refine ⟨w, fun g hg hc ↦ ?_⟩
  have hge (y) (hy : y ∈ 𝒜) : AnchorBound (extendAnchors g y) ν := by
    rw [extendAnchors_apply _ hy]
    exact hg _
  have hce (y) (hy : y ∈ 𝒜) : extendAnchors g y ∈ G.complexified := by
    rw [extendAnchors_apply _ hy]
    exact hc _
  have hν := hanchor.trans hchart
  obtain ⟨hl, he, ho, hreal⟩ :=
    rotation_spec hG hs h𝒜 (fun y hy ↦ (hw y hy).hv) hr hν hge hce
  refine ⟨hl, ?_, ?_, ho, fun x ↦ Subgroup.subset_closure ⟨_, hl x, rfl⟩, ?_,
    inSet_rotation hL hComplex hρ hpos hj hk hX hP h𝒜 hz hw hr hν h₀ hanchor hge hce hq hroom⟩
  · intro y
    dsimp only [form]
    rw [twistInterp_apply hs h𝒜 _ y.2, invExponent, extendAnchors_apply _ y.2]
    rfl
  · intro y
    exact (he y y.2).trans (congrArg Inv.inv (extendAnchors_apply g y.2))
  · intro h
    have h' (y) (hy : y ∈ 𝒜) : extendAnchors g y ∈ G.carrier := by
      rw [extendAnchors_apply _ hy]
      exact h _
    refine ⟨fun x ↦ ?_, hreal h', fun hP' ↦ real_pair_rotation hP' (hreal h')⟩
    exact (twistInterp_mem hG (fun y hy ↦ (hw y hy).hv) x).2 fun y hy ↦
      invExponent_mem_lie hr (h' y hy) ((hge y hy).2.trans hν)

end CoreLean.WilsonLoop.LumpedRotation
