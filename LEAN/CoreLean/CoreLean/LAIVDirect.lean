module

public import CoreLean.LAIVReal
public import CoreLean.LAKBounds
public import CoreLean.LAFieldNear
public import CoreLean.FT1
public import CoreLean.ParameterContinuity
public import CoreLean.LADirectHolo

@[expose] public section

/-! # `prop:localised-action`(iv): the constituents of the first kind are continuous in the parameter

BALABAN_CORE.tex, proof of `prop:localised-action`(iv): "Let `D` be the convex open set of the `1`-forms `𝐀` on the
bonds of `X` with values in `𝔤^c` for which the first three quantities of `eq:shift-domain` are less than `α₂`, and
let `F_h(𝐀)` be the value of `𝐄^{(j)}_h(X, ·, z)` at the moved pair `eq:moved-pair` with `ψ' = 0`. By
`prop:space-stability`(ii), `F_h` is holomorphic on `D` and bounded by `E₀e^{-κd_j(X)}`; for real `𝐀` the moved pair
is a real pair of `𝔘^c_j(X; α₀, α₁)` […], so that `F_h(𝐀)` is continuous in `h` there. By
`lem:parameter-continuity` the derivative `DF_h` is continuous in `(h, 𝐀)` on `𝒫 × D`, and
`D_{X,ζ_□}(t) = DF_h(t𝓗)[ζ_□𝓗]` with […] `t𝓗 ∈ D` […]; so `D_{X,ζ_□}(t)` is continuous in `h`, uniformly in
`t ∈ [0, 1]`, and so is `𝖪_𝔠`."

The three quantities are those of `FieldBounds` at the representative `U` of the pair, and `D` is the set of fields
`𝐀` with `FieldBounds` at some `ρ < α₂` (`shiftDom`). It is open by `FieldBounds.of_near`, convex because the three
quantities are seminorms (`FieldBounds.add`, `FieldBounds.smul`), and contains `0` (`FieldBounds.zero_form`). The
fields are the elements of `LieField` on the index set `Fin 4 × Site`, read as `1`-forms by `toForm`; `ofForm` is the
projection of a `1`-form onto them.
* `FieldBounds.add`, `FieldBounds.self`, `FieldBounds.zero_form`, `toForm`, `ofForm`, `shiftDom`, `isOpen_shiftDom`,
  `convex_shiftDom`, `zero_mem_shiftDom`, `smul_mem_shiftDom`, `moved_deriv_continuous`, `KDirect_integral_param`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational
  ParameterContinuity

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The three quantities of `eq:shift-domain` are seminorms -/

/-- **`FieldBounds` add.** -/
theorem FieldBounds.add {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 S)}
    {βd h₁ h₂ : ℝ} {H₁ H₂ : Form1 N (SequenceAverages.N0 S)} (hF₁ : FieldBounds S X j U βd h₁ H₁)
    (hF₂ : FieldBounds S X j U βd h₂ H₂) : FieldBounds S X j U βd (h₁ + h₂) (H₁ + H₂) := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hg : Transports.gradU (aC S) U (H₁ + H₂) =
      fun i y => Transports.gradU (aC S) U H₁ i y + Transports.gradU (aC S) U H₂ i y :=
    funext fun i => funext fun y => by
      have h := gradU_add_smul (aC S) U H₁ H₂ 1 i y
      rwa [one_smul, one_smul] at h
  refine ⟨?_, ?_, ?_⟩
  · have hle : sup1On S X (H₁ + H₂) ≤ sup1On S X H₁ + sup1On S X H₂ :=
      supOn_add_le (fun q : Fin 4 × _ => H₁ q.1 q.2) (fun q : Fin 4 × _ => H₂ q.1 q.2)
    have m := mul_le_mul_of_nonneg_left hle hsj.le
    rw [mul_add] at m
    linarith only [m, hF₁.sup, hF₂.sup]
  · have hle : supGradOn S X U (H₁ + H₂) ≤ supGradOn S X U H₁ + supGradOn S X U H₂ := by
      unfold supGradOn
      rw [hg]
      exact supOn_add_le (fun q : Fin 4 × Fin 4 × _ => Transports.gradU (aC S) U H₁ (q.1, q.2.1) q.2.2)
        (fun q : Fin 4 × Fin 4 × _ => Transports.gradU (aC S) U H₂ (q.1, q.2.1) q.2.2)
    have m := mul_le_mul_of_nonneg_left hle (sq_nonneg (sp S.L S.k j))
    rw [mul_add] at m
    linarith only [m, hF₁.grad, hF₂.grad]
  · have hle : holderGradOn S X j U βd (H₁ + H₂) ≤ holderGradOn S X j U βd H₁ + holderGradOn S X j U βd H₂ := by
      unfold holderGradOn
      rw [hg]
      exact holderNormOn_add_le
    have m := mul_le_mul_of_nonneg_left hle (sq_nonneg (sp S.L S.k j))
    rw [mul_add] at m
    linarith only [m, hF₁.holder, hF₂.holder]

omit [NeZero N] in
/-- **Every field has `FieldBounds` at the sum of its three quantities.** -/
theorem FieldBounds.self (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (U : Config N (SequenceAverages.N0 S))
    (βd : ℝ) (H : Form1 N (SequenceAverages.N0 S)) :
    FieldBounds S X j U βd (sp S.L S.k j * sup1On S X H + sp S.L S.k j ^ 2 * supGradOn S X U H +
      sp S.L S.k j ^ 2 * holderGradOn S X j U βd H) H := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have a1 : 0 ≤ sp S.L S.k j * sup1On S X H := mul_nonneg hsj.le (supOn_nonneg fun _ => norm_nonneg _)
  have a2 : 0 ≤ sp S.L S.k j ^ 2 * supGradOn S X U H := mul_nonneg (sq_nonneg _) (supOn_nonneg fun _ => norm_nonneg _)
  have a3 : 0 ≤ sp S.L S.k j ^ 2 * holderGradOn S X j U βd H := mul_nonneg (sq_nonneg _) holderNormOn_nonneg
  exact ⟨by linarith only [a2, a3], by linarith only [a1, a3], by linarith only [a1, a2]⟩

omit [NeZero N] in
/-- **The zero field has `FieldBounds` at `0`.** -/
theorem FieldBounds.zero_form (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ)
    (U : Config N (SequenceAverages.N0 S)) (βd : ℝ) :
    FieldBounds S X j U βd 0 (0 : Form1 N (SequenceAverages.N0 S)) := by
  have h := (FieldBounds.self S X j U βd 0).smul (s := 0) (ρ := 0) (by rw [norm_zero])
  rwa [zero_mul, zero_smul] at h

omit [NeZero N] in
/-- **`FieldBounds` give nonnegative bounds.** -/
theorem FieldBounds.nonneg {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {U : Config N (SequenceAverages.N0 S)}
    {βd h : ℝ} {H : Form1 N (SequenceAverages.N0 S)} (hF : FieldBounds S X j U βd h H) : 0 ≤ h :=
  (mul_nonneg (Lattices.sp_pos (k := S.k) S.Lpos j).le (supOn_nonneg fun _ => norm_nonneg _)).trans hF.sup

/-! ### Fields with values in `𝔤^c` as `1`-forms -/

variable (S : SeqDom)

/-- The fields with values in `𝔤^c` on the bonds of the torus. -/
abbrev BondField (G : GaugeGroup N) (hGc : IsClosed G.mats) :=
  LieField (ι := Fin 4 × Site (SequenceAverages.N0 S)) G hGc

/-- **A field read as a `1`-form.** -/
def toForm (hGc : IsClosed G.mats) : BondField S G hGc →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z μ x => z.val (μ, x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [NeZero N] in
lemma toForm_apply (hGc : IsClosed G.mats) (z : BondField S G hGc) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    toForm S hGc z μ x = z.val (μ, x) := rfl

omit [NeZero N] in
lemma toForm_mem (hGc : IsClosed G.mats) (z : BondField S G hGc) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    toForm S hGc z μ x ∈ G.lieC :=
  (GaugeGroup.mem_lieCSubmodule _).mp (Submodule.mem_pi.mp z.property (μ, x) (mem_univ _))

/-- **The projection of a `1`-form onto the fields with values in `𝔤^c`.** -/
def ofForm (hG : G.LieInput) (hGc : IsClosed G.mats) : Form1 N (SequenceAverages.N0 S) →L[ℂ] BondField S G hGc :=
  LinearMap.toContinuousLinearMap
    { toFun := fun H => ⟨fun i => formProj hG H i.1 i.2, Submodule.mem_pi.mpr fun i _ =>
        (GaugeGroup.mem_lieCSubmodule _).mpr (formProj_mem hG H i.1 i.2)⟩
      map_add' := fun A B => Subtype.ext (funext fun i => by simp [map_add])
      map_smul' := fun c A => Subtype.ext (funext fun i => by simp [map_smul]) }

lemma toForm_ofForm (hG : G.LieInput) (hGc : IsClosed G.mats) {H : Form1 N (SequenceAverages.N0 S)}
    (hH : ∀ μ x, H μ x ∈ G.lieC) : toForm S hGc (ofForm S hG hGc H) = H := by
  conv_rhs => rw [← formProj_of_mem hG hH]
  funext μ x
  rfl

/-! ### The domain -/

/-- **The domain of `prop:localised-action`(iv)**: the fields whose three quantities of `eq:shift-domain` at the
configuration `U` are less than `c`. -/
def shiftDom (hGc : IsClosed G.mats) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (U : Config N (SequenceAverages.N0 S))
    (βd c : ℝ) : Set (BondField S G hGc) :=
  toForm S hGc ⁻¹' {A | ∃ ρ < c, FieldBounds S X j U βd ρ A}

theorem isOpen_shiftDom (hGc : IsClosed G.mats) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ)
    {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier) {βd : ℝ} (hβ : 0 ≤ βd) (c : ℝ) :
    IsOpen (shiftDom S hGc X j U βd c) := by
  refine IsOpen.preimage (toForm S hGc).continuous (Metric.isOpen_iff.2 ?_)
  rintro A ⟨ρ, hρ, hF⟩
  have hK := fbConst_nonneg S j βd
  have hε : 0 < (c - ρ) / (fbConst S j βd + 1) := div_pos (by linarith only [hρ]) (by linarith only [hK])
  refine ⟨_, hε, fun A' hA' => ⟨ρ + fbConst S j βd * ‖A' - A‖, ?_, FieldBounds.of_near hU hβ hF⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hA'
  have e : (c - ρ) = (fbConst S j βd + 1) * ((c - ρ) / (fbConst S j βd + 1)) := by
    field_simp
  have m1 := mul_le_mul_of_nonneg_left hA'.le hK
  have m2 : fbConst S j βd * ((c - ρ) / (fbConst S j βd + 1)) < (fbConst S j βd + 1) * ((c - ρ) / (fbConst S j βd + 1)) :=
    mul_lt_mul_of_pos_right (by linarith only) hε
  linarith only [m1, m2, e]

theorem convex_shiftDom (hGc : IsClosed G.mats) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ)
    (U : Config N (SequenceAverages.N0 S)) (βd c : ℝ) : Convex ℝ (shiftDom S hGc X j U βd c) := by
  have h0 : Convex ℝ {A : Form1 N (SequenceAverages.N0 S) | ∃ ρ < c, FieldBounds S X j U βd ρ A} := by
    rintro A ⟨ρ₁, hρ₁, hF₁⟩ B ⟨ρ₂, hρ₂, hF₂⟩ a b ha hb hab
    have hF₁' : FieldBounds S X j U βd (max ρ₁ ρ₂) A := ⟨hF₁.sup.trans (le_max_left _ _),
      hF₁.grad.trans (le_max_left _ _), hF₁.holder.trans (le_max_left _ _)⟩
    have hF₂' : FieldBounds S X j U βd (max ρ₁ ρ₂) B := ⟨hF₂.sup.trans (le_max_right _ _),
      hF₂.grad.trans (le_max_right _ _), hF₂.holder.trans (le_max_right _ _)⟩
    have hA := hF₁'.smul (s := (a : ℂ)) (ρ := a) (by rw [Complex.norm_real, Real.norm_of_nonneg ha])
    have hB := hF₂'.smul (s := (b : ℂ)) (ρ := b) (by rw [Complex.norm_real, Real.norm_of_nonneg hb])
    refine ⟨max ρ₁ ρ₂, max_lt hρ₁ hρ₂, ?_⟩
    have hs := hA.add hB
    rw [← add_mul, hab, one_mul] at hs
    rwa [RCLike.real_smul_eq_coe_smul (K := ℂ) a A, RCLike.real_smul_eq_coe_smul (K := ℂ) b B]
  exact h0.linear_preimage ((toForm S hGc).restrictScalars ℝ).toLinearMap

omit [NeZero N] in
theorem zero_mem_shiftDom (hGc : IsClosed G.mats) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ)
    (U : Config N (SequenceAverages.N0 S)) (βd : ℝ) {c : ℝ} (hc : 0 < c) : (0 : BondField S G hGc) ∈ shiftDom S hGc X j U βd c :=
  ⟨0, hc, by rw [map_zero]; exact FieldBounds.zero_form S X j U βd⟩

omit [NeZero N] in
theorem smul_mem_shiftDom (hGc : IsClosed G.mats) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ)
    (U : Config N (SequenceAverages.N0 S)) (βd c : ℝ) {z : BondField S G hGc} (hz : z ∈ shiftDom S hGc X j U βd c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((t : ℂ) • z) ∈ shiftDom S hGc X j U βd c := by
  obtain ⟨ρ, hρ, hF⟩ := hz
  have hs := hF.smul (s := (t : ℂ)) (ρ := t) (by rw [Complex.norm_real, Real.norm_of_nonneg ht.1])
  refine ⟨t * ρ, lt_of_le_of_lt (mul_le_of_le_one_left hF.nonneg ht.2) hρ, ?_⟩
  rwa [map_smul]

/-! ### The derivative of the moved term -/

variable {S}

omit [NeZero N] in
/-- The continuation by `id` of a supported configuration with values in `G` has its values in `G`. -/
theorem supportedConfigValue_mem_G {W : Set (Site (SequenceAverages.N0 S))} {U : SupportedConfig S W N}
    (hU : ∀ b, U b ∈ G.carrier) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    supportedConfigValue S W U μ x ∈ G.carrier := by
  unfold supportedConfigValue
  split_ifs
  · exact hU _
  · exact G.carrier.one_mem

/-- **The fields of the domain give quadruples of the shift domain** with `ψ' = 0`. -/
theorem quads_of_shiftDom {hG : G.LieInput} (hGc : IsClosed G.mats) (Q : PairSetting hG S) {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ c : ℝ} {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N}
    {A' : XBonds S X → Mat} (hrep : PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A') {w : BondField S G hGc}
    (hw : w ∈ shiftDom S hGc X j (supportedConfigValue S (fineSet S X) U) Q.βd c) :
    (q, toForm S hGc w, (0 : Form0 N (SequenceAverages.N0 S))) ∈ shiftQuads Q j X α₀ α₁ c := by
  obtain ⟨ρ, hρ, hF⟩ := hw
  have hρ0 := hF.nonneg
  refine ⟨U, A', hrep, toForm_mem S hGc w, fun _ => (G.lieCSubmodule hG).zero_mem, ρ, hρ.le,
    hF.sup, hF.grad, hF.holder, ?_, ?_⟩
  · rw [sup0On_zero, mul_zero]; exact hρ0
  · rw [holder0On_zero, mul_zero]; exact hρ0

/-- **The derivative of the term at the moved pair is continuous in the parameter and the field**
(`lem:parameter-continuity` with `m = 1` for `F_h(𝐀) = 𝐄_h(X, (e^{ia₀𝐀}𝐔, 𝐉 + D^*_𝐔D_𝐔𝐀 + 𝐅(𝐔, 𝐀)), z)`). -/
theorem moved_deriv_continuous {P : Type*} [TopologicalSpace P] (hG : G.LieInput) (hGc : IsClosed G.mats)
    (Q : PairSetting hG S) {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ c : ℝ} (hc : 0 < c)
    {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}
    (hrep : PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A') (hq₁ : ∀ b, q.1 b ∈ G.carrier)
    (hq₂ : ∀ b, q.2 b ∈ G.lie) (hβ : 0 ≤ Q.βd) (E : P → TermFamily (N := N) S) (z₀ : Tor (ellT S.L S.mT)) {K : ℝ}
    (hbd : ∀ p, ∀ x ∈ shiftQuads Q j X α₀ α₁ c, movedPair S hG x.1 x.2.1 x.2.2 ∈ pairSpace₂ Q j X α₀ α₁ ∧
      ‖E p X (movedPair S hG x.1 x.2.1 x.2.2) z₀‖ ≤ K)
    (hhol : ∀ p, ∀ {O : Set (BondField S G hGc)}, IsOpen O → ∀ Af : BondField S G hGc → Form1 N (SequenceAverages.N0 S),
      DifferentiableOn ℂ Af O → (∀ w ∈ O, (q, Af w, (0 : Form0 N (SequenceAverages.N0 S))) ∈ shiftQuads Q j X α₀ α₁ c) →
      DifferentiableOn ℂ (fun w => E p X (movedPair S hG q (Af w) 0) z₀) O)
    (hE : ∀ q' ∈ pairSpace₂ Q j X α₀ α₁, (∀ b, q'.1 b ∈ G.carrier) → (∀ b, q'.2 b ∈ G.lie) →
      Continuous (fun p => E p X q' z₀)) :
    Continuous (fun x : P × shiftDom S hGc X j (supportedConfigValue S (fineSet S X) U) Q.βd c =>
      iteratedFDeriv ℂ 1 (fun w => E x.1 X (movedPair S hG q (toForm S hGc w) 0) z₀) x.2.val) := by
  set D := shiftDom S hGc X j (supportedConfigValue S (fineSet S X) U) Q.βd c with hD
  have hDo : IsOpen D := isOpen_shiftDom S hGc X j (supportedConfigValue_mem_G hrep.real_mem) hβ c
  have hDc : Convex ℝ D := convex_shiftDom S hGc X j _ Q.βd c
  -- the real points
  set V : Set (BondField S G hGc) := {w | w ∈ D ∧ ∀ i, w.val i ∈ G.lie} with hV
  have hVo : ∀ w ∈ V, ∃ ε > 0, ∀ v : BondField S G hGc, (∀ i, v.val i ∈ G.lie) → ‖v - w‖ < ε → v ∈ V := by
    rintro w ⟨hw, -⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hDo w hw
    exact ⟨ε, hε, fun v hv hn => ⟨hball (by rwa [Metric.mem_ball, dist_eq_norm]), hv⟩⟩
  have hVne : V.Nonempty :=
    ⟨0, zero_mem_shiftDom S hGc X j _ Q.βd hc, fun _ => by
      show (0 : Mat) ∈ G.lie
      exact G.zero_mem_lie⟩
  have hF : ∀ p, AnalyticOnNhd ℂ (fun w => E p X (movedPair S hG q (toForm S hGc w) 0) z₀) D := fun p =>
    HoloOsgood.analyticOnNhd_of_differentiableOn hDo (hhol p hDo (toForm S hGc)
      (toForm S hGc).differentiable.differentiableOn fun w hw => quads_of_shiftDom hGc Q hrep hw)
  have hb : ∀ p, ∀ w ∈ D, ‖E p X (movedPair S hG q (toForm S hGc w) 0) z₀‖ ≤ max K 0 := fun p w hw =>
    ((hbd p _ (quads_of_shiftDom hGc Q hrep hw)).2).trans (le_max_left _ _)
  have hreal : ∀ w ∈ V, Continuous (fun p => E p X (movedPair S hG q (toForm S hGc w) 0) z₀) := by
    rintro w ⟨hw, hwr⟩
    refine continuous_iff_continuousAt.2 fun p => ?_
    have hmem := (hbd p _ (quads_of_shiftDom hGc Q hrep hw)).1
    obtain ⟨r1, r2⟩ := movedPair_real S hG hq₁ hq₂ (A := toForm S hGc w) fun μ x => hwr (μ, x)
    exact (hE _ hmem r1 r2).continuousAt
  exact (parameter_continuity (D := D) (V := V) G hGc hDo hDc (fun w hw => hw.1) (fun w hw => hw.2) hVne hVo hF (le_max_right K 0) hb
    hreal 1).2

/-- **`D_{X,ζ}(t) = DF(t𝓗)[ζ𝓗]`**: the integrand of a constituent of the first kind is the derivative of the term
at the moved pair (`directTerm`, the chain rule along the line `τ ↦ t𝓗 + τζ𝓗`). -/
theorem directTerm_eq_fderiv (hG : G.LieInput) (hGc : IsClosed G.mats) (E : TermFamily (N := N) S)
    {X : Set (Tor (ellT S.L S.mT))} (z₀ : Tor (ellT S.L S.mT)) (q : PairOn (N := N) S X)
    {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ μ x, H μ x ∈ G.lieC) (ζ : Site (SequenceAverages.N0 S) → ℝ) (t : ℂ)
    (hd : DifferentiableAt ℂ (fun w => E X (movedPair S hG q (toForm S hGc w) 0) z₀) (t • ofForm S hG hGc H)) :
    directTerm S hG E z₀ q H ζ t = fderiv ℂ (fun w => E X (movedPair S hG q (toForm S hGc w) 0) z₀)
      (t • ofForm S hG hGc H) (ofForm S hG hGc (zetaField S ζ H)) := by
  have hζ : ∀ μ x, zetaField S ζ H μ x ∈ G.lieC := fun μ x =>
    (G.lieCSubmodule hG).smul_mem ((ζ x : ℝ) : ℂ) (hH μ x)
  set v := ofForm S hG hGc (zetaField S ζ H)
  have hl : HasDerivAt (fun τ : ℂ => t • ofForm S hG hGc H + τ • v) v 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (t • ofForm S hG hGc H)
    simpa only [id, one_smul] using h
  have hd' : DifferentiableAt ℂ (fun w => E X (movedPair S hG q (toForm S hGc w) 0) z₀)
      (t • ofForm S hG hGc H + (0 : ℂ) • v) := by rwa [zero_smul, add_zero]
  have hc := hd'.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hl
  rw [zero_smul, add_zero] at hc
  have e : (fun τ : ℂ => E X (movedPair S hG q (t • H + τ • zetaField S ζ H) 0) z₀) =
      (fun w => E X (movedPair S hG q (toForm S hGc w) 0) z₀) ∘ fun τ : ℂ => t • ofForm S hG hGc H + τ • v := by
    funext τ
    simp only [Function.comp_apply, map_add, map_smul, v, toForm_ofForm S hG hGc hH, toForm_ofForm S hG hGc hζ]
  unfold directTerm
  rw [e, hc.deriv]

/-- **A constituent of the first kind is continuous in the parameter and the field**: `(h, 𝓗) ↦ ∫₀¹ D_{X,ζ}(t) dt` at
the restriction of the projected field to `X` is continuous where that restriction lies in the domain. -/
theorem directInt_param_continuousOn {P : Type*} [TopologicalSpace P] (hG : G.LieInput) (hGc : IsClosed G.mats)
    (Q : PairSetting hG S) {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ c : ℝ} (hc : 0 < c)
    {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}
    (hrep : PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A') (hq₁ : ∀ b, q.1 b ∈ G.carrier)
    (hq₂ : ∀ b, q.2 b ∈ G.lie) (hβ : 0 ≤ Q.βd) (E : P → TermFamily (N := N) S) (z₀ : Tor (ellT S.L S.mT)) {K : ℝ}
    (hbd : ∀ p, ∀ x ∈ shiftQuads Q j X α₀ α₁ c, movedPair S hG x.1 x.2.1 x.2.2 ∈ pairSpace₂ Q j X α₀ α₁ ∧
      ‖E p X (movedPair S hG x.1 x.2.1 x.2.2) z₀‖ ≤ K)
    (hhol : ∀ p, ∀ {O : Set (BondField S G hGc)}, IsOpen O → ∀ Af : BondField S G hGc → Form1 N (SequenceAverages.N0 S),
      DifferentiableOn ℂ Af O → (∀ w ∈ O, (q, Af w, (0 : Form0 N (SequenceAverages.N0 S))) ∈ shiftQuads Q j X α₀ α₁ c) →
      DifferentiableOn ℂ (fun w => E p X (movedPair S hG q (Af w) 0) z₀) O)
    (hE : ∀ q' ∈ pairSpace₂ Q j X α₀ α₁, (∀ b, q'.1 b ∈ G.carrier) → (∀ b, q'.2 b ∈ G.lie) →
      Continuous (fun p => E p X q' z₀)) (ζ : Site (SequenceAverages.N0 S) → ℝ) :
    ContinuousOn (fun x : P × Form1 N (SequenceAverages.N0 S) =>
        ∫ t in (0 : ℝ)..1, directTerm S hG (E x.1) z₀ q (restrictH X (formProj hG x.2)) ζ t)
      (univ ×ˢ {H | ofForm S hG hGc (restrictH X (formProj hG H)) ∈
        shiftDom S hGc X j (supportedConfigValue S (fineSet S X) U) Q.βd c}) := by
  set D := shiftDom S hGc X j (supportedConfigValue S (fineSet S X) U) Q.βd c with hD
  have hDo : IsOpen D := isOpen_shiftDom S hGc X j (supportedConfigValue_mem_G hrep.real_mem) hβ c
  have hcont := moved_deriv_continuous hG hGc Q hc hrep hq₁ hq₂ hβ E z₀ hbd hhol hE
  set W : Set (P × Form1 N (SequenceAverages.N0 S)) :=
    univ ×ˢ {H | ofForm S hG hGc (restrictH X (formProj hG H)) ∈ D} with hW
  -- the field and its continuity
  have hRc : Continuous (fun H : Form1 N (SequenceAverages.N0 S) => restrictH X (formProj hG H)) := by
    simpa only [Function.comp_def, restrictHL_apply] using (restrictHL S X).continuous.comp (formProj hG).continuous
  have hRl : ∀ H : Form1 N (SequenceAverages.N0 S), ∀ μ x, restrictH X (formProj hG H) μ x ∈ G.lieC := fun H =>
    restrictH_lie hG (formProj_mem hG H)
  have hζc : Continuous (zetaField S ζ : Form1 N (SequenceAverages.N0 S) → Form1 N (SequenceAverages.N0 S)) := by
    refine continuous_pi fun ν => continuous_pi fun x => ?_
    show Continuous fun H : Form1 N (SequenceAverages.N0 S) => ((ζ x : ℝ) : ℂ) • H ν x
    fun_prop
  -- the integrand with the variable clamped to `[0, 1]`
  let cl : ℝ → ℝ := fun t => (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hcl : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hcl01 : ∀ t, cl t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  let φ : W × ℝ → (P × D) × BondField S G hGc := fun y =>
    ((y.1.1.1, ⟨((cl y.2 : ℝ) : ℂ) • ofForm S hG hGc (restrictH X (formProj hG y.1.1.2)),
      smul_mem_shiftDom S hGc X j _ Q.βd c y.1.2.2 (hcl01 y.2)⟩),
      ofForm S hG hGc (zetaField S ζ (restrictH X (formProj hG y.1.1.2))))
  have hφ : Continuous φ := by
    have hx : Continuous (fun y : W × ℝ => y.1.1.2) := continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
    refine ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (Continuous.subtype_mk ?_ _)).prodMk ((ofForm S hG hGc).continuous.comp (hζc.comp (hRc.comp hx)))
    exact (Complex.continuous_ofReal.comp (hcl.comp continuous_snd)).smul
      ((ofForm S hG hGc).continuous.comp (hRc.comp hx))
  let g : (P × D) × BondField S G hGc → ℂ := fun y =>
    iteratedFDeriv ℂ 1 (fun w => E y.1.1 X (movedPair S hG q (toForm S hGc w) 0) z₀) y.1.2.val (fun _ => y.2)
  have hg : Continuous g := continuous_eval.comp ((hcont.comp continuous_fst).prodMk (continuous_pi fun _ => continuous_snd))
  let f : W → ℝ → ℂ := fun x t => directTerm S hG (E x.1.1) z₀ q (restrictH X (formProj hG x.1.2)) ζ (cl t)
  have hfg : Function.uncurry f = g ∘ φ := by
    funext y
    obtain ⟨x, t⟩ := y
    have hmem := smul_mem_shiftDom S hGc X j _ Q.βd c x.2.2 (hcl01 t)
    have hd : DifferentiableAt ℂ (fun w => E x.1.1 X (movedPair S hG q (toForm S hGc w) 0) z₀)
        (((cl t : ℝ) : ℂ) • ofForm S hG hGc (restrictH X (formProj hG x.1.2))) :=
      ((hhol x.1.1 hDo (toForm S hGc) (toForm S hGc).differentiable.differentiableOn
        fun w hw => quads_of_shiftDom hGc Q hrep hw) _ hmem).differentiableAt (hDo.mem_nhds hmem)
    simp only [Function.uncurry_apply_pair, Function.comp_apply, f, g, φ]
    rw [iteratedFDeriv_one_apply]
    exact directTerm_eq_fderiv hG hGc (E x.1.1) z₀ q (hRl x.1.2) ζ _ hd
  have hf : Continuous (Function.uncurry f) := by rw [hfg]; exact hg.comp hφ
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) hf 0 1
  rw [continuousOn_iff_continuous_domRestrict]
  refine hint.congr fun x => ?_
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  simp only [f, cl, projIcc_of_mem zero_le_one ht]

end RetainedSmallField
end CoreLean
