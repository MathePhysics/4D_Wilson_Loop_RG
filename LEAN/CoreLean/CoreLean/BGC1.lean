module

public import CoreLean.CovGaugeIIIb
public import CoreLean.CovGaugeI
public import CoreLean.NearZoneReal
public import CoreLean.LP4j
public import CoreLean.ScaleCubes

@[expose] public section

/-! # `lem:background-cubes`: the background in the gauges of the good cubes

BALABAN_CORE.tex, `lem:background-cubes` (l. 11283): with `α^b ≔ B₃ε₁`, `2Mα^b ≤ min{c₁₁, c''₄}`, `2C'_dα^b ≤ a^v_1`,
for `1 ≤ l ≤ n + 1` and a good cube `□ ∈ 𝒢_l` (`IsGood S m k`, `l = m + 1`): the restriction of `(U_{n+1}, J(U_{n+1}))`
to `□₀` with `A' = 0` is a representative of `𝔘^c_l(□₀; α^b, α^b)` for the cubes at scale `l − 1`; its derived minimiser
of the order `l` on `□₀` is its transform by a gauge transformation which is `id` on the determining set; and with a
gauge of the cube of `prop:cube-gauge` and `Θ` of `def:covariant-gauge`, which have their values in `G` and `𝔤`,
`U^Θ = e^{ia₀𝔥}` on the bonds of `□₀`.

The proof is the core's. Since `□₀ ⊂ □^{∼8} ⊂ Ω_l`, the regularity of `U` with `α^b` bounds the plaquettes and the
current on `□₀` at the index `l`; the condition (iv) and the derived minimiser come from the critical field
(`derived_bounds_critical`, `critical_derived_gauge`, the proof of `lem:critical-membership` on `X = □₀`, which uses no
gauges of boxes: the core's "the condition (i) asks for no gauge on the cube `□₀`"); `U^Θ = e^{ia₀𝔥}` is
`cube_theta_gauge`, and the values in `G` are `cube_theta_i` and the reality of the gauge of the cube.

Lean form: "`ε₁ = 2α^b` admissible for `thm:background-field`" is the smallness of `critical_membership` (`α^b ≤ c`,
`L²α^b ≤ c`, `L²B₃·2α^b ≤ c`, `C'_d·2α^b ≤ a'^v_1`, `2α^b ≤ a^v_1`); `2Mα^b ≤ c₁₁` is `M(α^b + α^b) ≤ c`; the gauge of
the cube is any gauge with the factorisation of `prop:cube-gauge` (`w = w_rw_c`, `‖w_c − id‖ ≤ C₁₇M(α'₀ + α'₁) ≤ ½`).
* `background_cubes`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **`lem:background-cubes`** (see the module documentation). -/
theorem background_cubes (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportCollar S W →
    ∀ (U : Config N (SequenceAverages.N0 S)), (∀ μ x, U μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG W U Q.P.aV0 → CriticalField S hG U →
    ∀ αb : ℝ, 0 < αb → RetainedBaseFieldBounds (S := S) hG W U αb →
      (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c → αb ≤ c → (S.L : ℝ) ^ 2 * αb ≤ c →
      (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * αb)) ≤ c → Q.P.C_d' * (2 * αb) ≤ Q.P.aV1' → 2 * αb ≤ Q.P.aV1 →
    ∀ (m : ℕ) (hn : m + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S m)), IsGood S m k →
      -- the representative
      CubePairRep Q (m + 1) hn (cube0 S m k) αb αb (restrictPair S (cube0 S m k) U (current (aC S) hG U))
        (restrictSupport S (fineSet S (cube0 S m k)) U) 0 ∧
      -- the derived minimiser
      (∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧
        (∀ y : BPt (derivedSeq S hG Q.P Q.mc (m + 1) hn Q.mc_le (cube0 S m k)), u (crd S 0 y.val.2) = 1) ∧
        ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k)) μ →
          cubeDerived Q m hn k (restrictPair S (cube0 S m k) U (current (aC S) hG U))
            (restrictSupport S (fineSet S (cube0 S m k)) U) μ x =
          (pairConfig S (restrictPair S (cube0 S m k) U (current (aC S) hG U))).gauge u μ x) ∧
      -- `U^Θ = e^{ia₀𝔥}`, with `Θ` and `𝔥` in `G` and `𝔤`
      ∀ (g : CubeGauge Q m hn k αb αb (baseSite S m k)) (C₁₇ : ℝ), 0 ≤ C₁₇ →
        C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb)) ≤ 1 / 2 →
        (∀ q U' A', CubePairRep Q (m + 1) hn (cube0 S m k) αb αb q U' A' →
          ∃ wr wc : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, wr x ∈ G.carrier) ∧
            ∀ x ∈ fineSet S (cube0 S m k), g.w q U' A' x = wr x * wc x ∧
              ‖((wc x : Matˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))) →
        (∀ x, cubeTheta g (restrictPair S (cube0 S m k) U (current (aC S) hG U))
          (restrictSupport S (fineSet S (cube0 S m k)) U) 0 x ∈ G.carrier) ∧
        (∀ μ y, g.h (restrictPair S (cube0 S m k) U (current (aC S) hG U))
          (restrictSupport S (fineSet S (cube0 S m k)) U) 0 μ y ∈ G.lie) ∧
        ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k)) μ →
          (pairConfig S (restrictPair S (cube0 S m k) U (current (aC S) hG U))).gauge
            (cubeTheta g (restrictPair S (cube0 S m k) U (current (aC S) hG U))
              (restrictSupport S (fineSet S (cube0 S m k)) U) 0) μ x =
          expU ((Complex.I * aC S) • g.h (restrictPair S (cube0 S m k) U (current (aC S) hG U))
            (restrictSupport S (fineSet S (cube0 S m k)) U) 0 μ x) := by
  classical
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cL, hcL, hLCM1⟩ := supported_regular_data_of_uniform_plaq G hGc (hS R₀) hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc (hS R₀) hh
  obtain ⟨cSmall, hcSmall, hChart⟩ := supportChart_exists_eps G hG hGc hconn (hS R₀) hh
  obtain ⟨c₁, hc₁, hIII⟩ := cube_theta_gauge G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₂, hc₂, hI⟩ := cube_theta_i G hG hGc R₀ P₀ hP₀
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  set c := min (min cL (min cmem cSmall)) (min c₁ c₂) with hcdef
  have hcpos : 0 < c := lt_min (lt_min hcL (lt_min hcmem hcSmall)) (lt_min hc₁ hc₂)
  have hcL' : c ≤ cL := (min_le_left _ _).trans (min_le_left _ _)
  have hcm' : c ≤ cmem := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcS' : c ≤ cSmall := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc₁' : c ≤ c₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hc₂' : c ≤ c₂ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hcpos, ?_⟩
  intro S Q hSL hSame hϱ hM h10 hRMS W hcolW U hUG hRegV hCrit αb hαb hReg hsm hαc hαLc hαBc hadm haV1 m hn k hgood
  have hSh : hS S = hS R₀ := by
    change (S.L - 1) / 2 = (R₀.L - 1) / 2
    rw [hSL]
  have hP : Q.P.Good := DerivedConstants.good_of_sameNumbers hSL hSame hP₀
  have hLCM1' := fun T (hT : hS T = hS S) => hLCM1 T (hT.trans hSh)
  have hMem' := fun T (hT : hS T = hS S) => hMem T (hT.trans hSh)
  have hChart' := fun Q' (hT : hS Q' = hS S) => hChart Q' (hT.trans hSh)
  set X := cube0 S m k with hXdef
  -- `□₀ ⊂ □^{∼8} ⊂ Ω_l`
  have hXΩ : X ⊆ S.Ω (m + 1) := fun y hy => hgood (tildeIter_mono S _ _ (by norm_num) hy)
  have hjk : m + 1 ≤ S.k := hn
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos (m + 1)
  have hXW : fineSet S X ⊆ W := fun y hy => hcolW.mem le_add_self (hXΩ hy)
  -- the plaquettes and the current at the index `l`
  have hlay := layer_of_support hcolW hReg (j := m + 1) le_add_self hjk
  have hPl : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ αb * (a0 S / sp S.L S.k (m + 1)) ^ 2 := fun μ ν x hμν hP =>
    hlay.1 μ ν x ⟨hXΩ hP.1, hXΩ hP.2.1, hXΩ hP.2.2.1, hXΩ hP.2.2.2⟩
  have hJ : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k (m + 1) ^ 3 * ‖current (aC S) hG U μ x‖ ≤ αb := by
    intro μ x hx
    have h := hlay.2 μ x (hXΩ hx.1) (hXΩ hx.2)
    have hp : 0 < sp S.L S.k (m + 1) ^ 3 := by positivity
    rw [le_div_iff₀ hp] at h
    linarith only [h]
  have hJl : ∀ μ x, current (aC S) hG U μ x ∈ G.lieC :=
    fun μ x => current_mem (aC S) hG (fun μ' x' => hComplex (hUG μ' x')) μ x
  -- the condition (iv): the derived bounds of the critical field
  have hD := derived_bounds_critical hGc hconn hComplex S Q hP hM hϱ hRMS hLCM1' hMem' hChart' hcolW U hUG hRegV hCrit hjk X
    hXΩ hXW hαb (hαc.trans hcL') (hαLc.trans hcm') (hαBc.trans hcS') hadm haV1 hPl hJ
  set q := restrictPair S X U (current (aC S) hG U) with hqdef
  set U' := restrictSupport S (fineSet S X) U with hU'def
  have hval : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → supportedConfigValue S (fineSet S X) U' μ x = U μ x :=
    fun μ x hx => support_config_value_on S _ U μ x hx
  have hD' : DerivedBounds S Q.P Q.mc Q.mc_le Q.m₁_le (m + 1) X αb (supportedConfigValue S (fineSet S X) U')
      (pairConfig S q) :=
    DerivedBounds.anti_congr subset_rfl (fun μ x hx => (hval μ x hx).symm) (fun μ x hx => (hval μ x hx).symm) hD
  have hcu : IsCubeUnion S (gridSide S (S.L ^ S.mM) (m + 1 - 1)) X := cube0_isCubeUnion_lower S hn k le_add_self le_rfl
  obtain ⟨hDH, -, hDW⟩ := hD' (m + 1) le_add_self le_rfl hjk X subset_rfl hcu
  have hdiv : sp S.L S.k (m + 1) / sp S.L S.k (m + 1) * αb = αb := by rw [div_self hspj.ne', one_mul]
  have hz : formValue S X (0 : XBonds S X → Mat) = 0 := by
    funext i x; simp [formValue]
  have hrep : CubePairRep Q (m + 1) hn X αb αb q U' 0 := by
    refine
      { second_mem := fun b => hJl b.val.1 b.val.2
        rep := fun b => by simp [hqdef, hU'def, restrictPair]
        real_mem := fun b => hUG b.val.1 b.val.2
        real_plaq := fun μ ν x hne hPq => by
          rw [plaq_restrict_eq (S := S) (X := X) U hPq]; exact hPl μ ν x hne hPq
        form_mem := fun _ => (G.lieCSubmodule hG).zero_mem
        form_sup := ?_
        form_grad := ?_
        plaq_bound := fun μ ν x hne hPq => by
          show hs ((plaq (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U)) μ ν x : Mat) - 1)
            ≤ _
          rw [plaq_restrict_eq (S := S) (X := X) U hPq]; exact hPl μ ν x hne hPq
        second_size := second_size_of_bound S hG Q.βd X _ (current (aC S) hG U) hαb.le hJl hJ
        derived_def := hDH
        derived_plaq := fun μ ν x hne hPq => by
          have := ((hDW _ (Or.inl rfl)).1 μ ν x hne hPq)
          rwa [hdiv] at this
        derived_current := fun μ x hx => by
          have := ((hDW _ (Or.inl rfl)).2 μ x hx)
          rwa [hdiv] at this }
    · rw [hz]
      have : sup1On S X (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
        (supOn_le_iff le_rfl).2 fun _ _ => by simp
      nlinarith
    · rw [hz]
      have : supGradOn S X (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U))
          (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
        (supOn_le_iff le_rfl).2 fun _ _ => by simp [Transports.gradU, Dfw, Ad]
      nlinarith [sq_nonneg (sp S.L S.k (m + 1))]
  -- the derived minimiser: `critical_derived_gauge` on `Z = □₀`
  obtain ⟨-, u, huG, hfix, hu⟩ := critical_derived_gauge hGc hconn S Q hP hM hϱ hRMS hLCM1' hMem' hChart' hcolW U hUG hRegV
    hCrit hjk X hXΩ hXW hαb (hαc.trans hcL') (hαLc.trans hcm') (hαBc.trans hcS') hadm haV1 hPl (m := m + 1)
    le_add_self le_rfl hjk X subset_rfl (j' := m + 1) le_add_self (by have := Q.mc_le; omega)
    (cube0_isCubeUnion_fine hn (mc_lt_mM S hM) k)
  have hfix' : ∀ y : BPt (derivedSeq S hG Q.P Q.mc (m + 1) hn Q.mc_le X), u (crd S 0 y.val.2) = 1 :=
    fun y => by
      have h1 := hfix y
      rw [ups_crd (cubeT S Q m hn k) y.property.1 y.property.2.1.2] at h1
      exact h1
  have hres : ∀ F F' : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ bondsOf (fineSet S X) μ → F μ x = F' μ x) →
      restrictSupport (cubeT S Q m hn k) (SeqDom.ef (cubeT S Q m hn k) ⁻¹' X) F =
        restrictSupport (cubeT S Q m hn k) (SeqDom.ef (cubeT S Q m hn k) ⁻¹' X) F' :=
    fun F F' hFF => funext fun b => hFF b.val.1 b.val.2 b.2
  have hgauge : ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      cubeDerived Q m hn k q U' μ x = (pairConfig S q).gauge u μ x := by
    intro μ x hx
    have e : cubeDerived Q m hn k q U' =
        derivedMinimiser S hG Q.P Q.mc (m + 1) hn Q.mc_le Q.m₁_le X U U :=
      derivedMinimiser_congr S hG Q.P Q.mc (m + 1) hn Q.mc_le Q.m₁_le X (hres _ _ hval) (hres _ _ hval)
    rw [e, hu μ x hx]
    show u x * U μ x * (u (x + unit _ μ))⁻¹ =
      u x * supportedConfigValue S (fineSet S X) U' μ x * (u (x + unit _ μ))⁻¹
    rw [hval μ x hx]
  refine ⟨hrep, ⟨u, huG, hfix', hgauge⟩, fun g C₁₇ hC hCε hfac => ?_⟩
  have hα0 : (0 : ℝ) ≤ αb := hαb.le
  have hpos : (0 : ℝ) < (S.L : ℝ) ^ S.mM * (αb + αb) :=
    mul_pos (pow_pos (by exact_mod_cast S.Lpos) _) (by linarith only [hαb])
  have hsm₁ : (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₁ := hsm.trans hc₁'
  have hsm₂ : (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₂ := hsm.trans hc₂'
  have hzero : ∀ b : XBonds S X, (0 : XBonds S X → Mat) b ∈ G.lie := fun _ => (G.lieSubmodule hG).zero_mem
  obtain ⟨-, hΘG, -⟩ := hI (S.L ^ S.mM * (αb + αb)) hpos hsm₂ S Q hSL hSame hϱ hM m hn k hα0 hα0 le_rfl g
    C₁₇ hC hCε hfac
  refine ⟨hΘG q U' 0 hrep hzero, (g.real q U' 0 hrep hzero).2, ?_⟩
  exact hIII (S.L ^ S.mM * (αb + αb)) hpos hsm₁ S Q hSL hSame hϱ hM h10 m hn k hα0 hα0 le_rfl g q U' 0 u
    hrep hfix' hgauge

end RetainedSmallField
end CoreLean

end
