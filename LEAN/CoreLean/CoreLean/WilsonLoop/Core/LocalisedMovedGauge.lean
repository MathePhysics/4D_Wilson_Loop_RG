module

public import CoreLean.WilsonLoop.Core.LocalisedMoved
public import CoreLean.WilsonLoop.Core.TransportedGauge
public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.CubeCovGc

/-!
# The locality and the invariance of the configurations of the walks at a complex configuration

Core, `lem:component-weight`(iv), proof, "The invariance": the configuration `(e^{ia₀𝒜(Z)}X)^{w(Z)}` of a walk at `e^{iZ}F` (`IsMovedMinimiser`) reads `F` and `Z` on the bonds of
the support `Y` only, and it is transformed with `F` and `Z` by a gauge transformation with values in `G` which is constant on the blocks. For small `Z` with values in
`𝔤` this is the covariance of the minimal configuration (`transportedMinimiser_gauge_of_eqOnBondsIn`); both sides are holomorphic, so that it holds for all `Z`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks DomainSeq SeqDom SequenceAverages SequenceIndex MultiscaleAverages SequenceOperators PairConcrete RetainedGauge RetainedVariational WalkLocal BlockFormDirichlet

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Holomorphic functions of a form with values in `𝔤^c` which agree at the small forms with values in `𝔤` agree**: for `Z = A + iB` the functions of `(a, b)` at
`aA + bB` are holomorphic on a convex set and agree at the real points near `0`. -/
theorem eq_of_real_forms_near {G : GaugeGroup N} (hG : G.LieInput) {ι κ : Type*} [Fintype ι] [Fintype κ] {ρ δ : ℝ} (hδ : 0 < δ) (hδρ : δ ≤ ρ)
    {f g : (ι → κ → Mat) → ℂ} (hf : ∀ Z : ι → κ → Mat, (∀ i j, Z i j ∈ G.lieC) → ‖Z‖ < ρ → AnalyticAt ℂ f Z)
    (hg : ∀ Z : ι → κ → Mat, (∀ i j, Z i j ∈ G.lieC) → ‖Z‖ < ρ → AnalyticAt ℂ g Z)
    (hreal : ∀ Z : ι → κ → Mat, (∀ i j, Z i j ∈ G.lie) → ‖Z‖ < δ → f Z = g Z) {Z : ι → κ → Mat} (hZ : ∀ i j, Z i j ∈ G.lieC) (hZρ : ‖Z‖ < ρ) : f Z = g Z := by
  choose A hA B hB hAB using hZ
  let γ : (Fin 2 → ℂ) → ι → κ → Mat := fun z => z 0 • A + z 1 • B
  have hγa : ∀ z, AnalyticAt ℂ γ z := fun z =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt z |>.smul analyticAt_const).add
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt z |>.smul analyticAt_const)
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun z => (hγa z).continuousAt
  have hγl : ∀ z i j, γ z i j ∈ G.lieC := fun z i j => (GaugeGroup.lieCSubmodule hG).add_mem
    ((GaugeGroup.lieCSubmodule hG).smul_mem _ (G.lie_subset_lieC (hA i j))) ((GaugeGroup.lieCSubmodule hG).smul_mem _ (G.lie_subset_lieC (hB i j)))
  have hγs : ∀ z, ‖γ (star z)‖ ≤ ‖γ z‖ := fun z => by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    have h1 : γ (star z) i j = (γ z i j).conjTranspose := by
      change star (z 0) • A i j + star (z 1) • B i j = (z 0 • A i j + z 1 • B i j).conjTranspose
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, (hA i j).1, (hB i j).1]
    rw [h1, Matrix.l2_opNorm_conjTranspose]
    exact (norm_le_pi_norm (γ z i) j).trans (norm_le_pi_norm (γ z) i)
  have hconv : ∀ s : ℝ, Convex ℝ {z | ‖γ z‖ < s} := fun s z hz z' hz' a b ha hb hab => by
    have h1 : γ (a • z + b • z') = a • γ z + b • γ z' := by
      funext i j
      change (a • z 0 + b • z' 0) • A i j + (a • z 1 + b • z' 1) • B i j = a • (z 0 • A i j + z 1 • B i j) + b • (z' 0 • A i j + z' 1 • B i j)
      simp only [Complex.real_smul, add_smul, smul_add, mul_smul, Complex.coe_smul]
      abel
    have h2 := convex_ball (0 : ι → κ → Mat) s (mem_ball_zero_iff.2 hz) (mem_ball_zero_iff.2 hz') ha hb hab
    rw [← h1] at h2
    exact mem_ball_zero_iff.1 h2
  have hopen : ∀ s : ℝ, IsOpen {z | ‖γ z‖ < s} := fun s => isOpen_lt hγc.norm continuous_const
  have hF : ∀ z, ‖γ z‖ < ρ → AnalyticAt ℂ (fun z => f (γ z) - g (γ z)) z := fun z hz =>
    ((hf _ (hγl z) hz).comp_of_eq (hγa z) rfl).fun_sub ((hg _ (hγl z) hz).comp_of_eq (hγa z) rfl)
  have h0 : γ 0 = 0 := by
    change (0 : ℂ) • A + (0 : ℂ) • B = 0
    rw [zero_smul, zero_smul, add_zero]
  -- near `0`
  have hsmall : ∀ z, ‖γ z‖ < δ → f (γ z) - g (γ z) = 0 := fun z hz =>
    eq_zero_of_real_points (F := fun z => f (γ z) - g (γ z)) (hopen δ) (hconv δ) (fun w hw => (hγs w).trans_lt hw) (fun w hw => hF w (lt_of_lt_of_le hw hδρ))
      (fun w hw hwr => sub_eq_zero.2 (hreal _ (fun i j => by
        have hr : ∀ k, w k = ((w k).re : ℂ) := fun k => (Complex.conj_eq_iff_re.1 (congrFun hwr k)).symm
        change w 0 • A i j + w 1 • B i j ∈ G.lie
        rw [hr 0, hr 1, Complex.coe_smul, Complex.coe_smul]
        exact (GaugeGroup.lieSubmodule hG).add_mem ((GaugeGroup.lieSubmodule hG).smul_mem _ (hA i j)) ((GaugeGroup.lieSubmodule hG).smul_mem _ (hB i j))) hw)) hz
  have hall := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun z => f (γ z) - g (γ z)) (U := {z | ‖γ z‖ < ρ}) (fun z hz => hF z hz)
    (hconv ρ).isPreconnected (z₀ := 0) (by change ‖γ 0‖ < ρ; rw [h0, norm_zero]; exact hδ.trans_le hδρ)
    (Filter.eventually_of_mem ((hopen δ).mem_nhds (by change ‖γ 0‖ < δ; rwa [h0, norm_zero])) hsmall)
  have h1 : γ ![1, Complex.I] = Z := by
    funext i j
    change (1 : ℂ) • A i j + Complex.I • B i j = Z i j
    rw [one_smul, hAB]
  have h2 := hall (x := ![1, Complex.I]) (by change ‖γ _‖ < ρ; rwa [h1])
  change f (γ _) - g (γ _) = 0 at h2
  rw [h1] at h2
  exact sub_eq_zero.1 h2

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- The configuration `(e^{ia₀𝒜(Z)}X)^{w(Z)}` of `IsMovedMinimiser`. -/
def DomainSeq.movedField (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R) (Y : Finset (Site S.size)) (n : ℕ) (hn : n + 1 ≤ S.k) (F : GField G S.size)
    (𝒜 : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom))
    (w : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN)
    (Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) : Config N (SequenceAverages.N0 D.toSeqDom) :=
  (AverageHolo.moveC (((D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn F) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)).extend 1).toConfig.cast
    D.size_eq_N0) (aC D.toSeqDom • 𝒜 Z)).gauge (w Z)

/-- The transform of a form by `s`, cut off to the bonds of `Y`. -/
def cutAd (Y : Finset (Site S.size)) (s : Site S.size → G.carrier) (Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) :
    Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat := fun μ x =>
  if (x.cast S.size_eq_nn.symm, μ).1 ∈ Y ∧ x.cast S.size_eq_nn.symm + unit _ μ ∈ Y then Ad (s (x.cast S.size_eq_nn.symm) : GLN) (Z μ x) else 0

theorem cutAd_apply {Y : Finset (Site S.size)} {s : Site S.size → G.carrier} {Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat} {μ : Fin 4} {x : Site S.size}
    (h : x ∈ Y) (h' : x + unit _ μ ∈ Y) : cutAd Y s Z μ (x.cast S.size_eq_nn) = Ad (s x : GLN) (Z μ (x.cast S.size_eq_nn)) := by
  rw [cutAd, Site.cast_symm_cast]
  exact ite_eq_left ⟨h, h'⟩

theorem norm_cutAd_le (Y : Finset (Site S.size)) (s : Site S.size → G.carrier) (Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) : ‖cutAd Y s Z‖ ≤ ‖Z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => ?_
  unfold cutAd
  split_ifs
  · rw [GaugeGroup.opNorm_Ad (s _).2]
    exact (norm_le_pi_norm (Z μ) x).trans (norm_le_pi_norm Z μ)
  · rw [norm_zero]; exact norm_nonneg _

theorem cutAd_analyticAt (Y : Finset (Site S.size)) (s : Site S.size → G.carrier) (Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) :
    AnalyticAt ℂ (cutAd Y s) Z := by
  refine analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => ?_
  unfold cutAd
  split_ifs
  · have h1 : AnalyticAt ℂ (fun Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat => Z μ x) Z :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (nn S.blockRadius S.mT S.k 0) => Mat) x).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (nn S.blockRadius S.mT S.k 0) → Mat) μ)).analyticAt Z
    exact (analyticAt_const.fun_mul h1).fun_mul analyticAt_const
  · exact analyticAt_const

omit [CompactSpace G.carrier] in
theorem cutAd_mem_lieC (hG : G.LieInput) (Y : Finset (Site S.size)) (s : Site S.size → G.carrier) {Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat}
    (hZ : ∀ μ x, Z μ x ∈ G.lieC) (μ : Fin 4) (x : Site (nn S.blockRadius S.mT S.k 0)) : cutAd Y s Z μ x ∈ G.lieC := by
  unfold cutAd
  split_ifs
  · exact RelativeAverage.Ad_mem_lieC_of_mem G (s _).2 (hZ μ x)
  · exact (GaugeGroup.lieCSubmodule hG).zero_mem

theorem cutAd_mem_lie (Y : Finset (Site S.size)) (s : Site S.size → G.carrier) {Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat}
    (hZ : ∀ μ x, Z μ x ∈ G.lie) (μ : Fin 4) (x : Site (nn S.blockRadius S.mT S.k 0)) : cutAd Y s Z μ x ∈ G.lie := by
  unfold cutAd
  split_ifs
  · exact GaugeGroup.Ad_mem_lie (s _).2 (hZ μ x)
  · exact GaugeGroup.zero_mem_lie G

/-- The gauge field `e^{iZ}F` for a form with values in `𝔤`. -/
theorem exists_field_moveC (F : GField G S.size) {Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat} (hZ : ∀ μ x, Z μ x ∈ G.lie) :
    ∃ F₁ : GField G S.size, (F₁.cast S.size_eq_nn).toConfig = AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z ∧
      ∀ μ x, (F₁ μ x : GLN) = expU (Complex.I • Z μ (x.cast S.size_eq_nn)) * (F μ x : GLN) := by
  refine ⟨fun μ x => ⟨expU (Complex.I • Z μ (x.cast S.size_eq_nn)) * (F μ x : GLN),
    G.carrier.mul_mem (RetainedSmallField.expU_mem_of_lie (hZ μ _)) (F μ x).2⟩, ?_, fun μ x => rfl⟩
  funext μ x
  obtain ⟨x, rfl⟩ := Site.cast_surjective S.size_eq_nn x
  rw [GField.toConfig_cast, Config.cast_apply_cast, AverageHolo.moveC, GField.toConfig_cast, Config.cast_apply_cast]
  rfl

variable {D : DomainSeq S e he R} {P : BoundaryNumbers G S e R} {Y : Finset (Site S.size)} {n : ℕ} {hn : n + 1 ≤ S.k}

/-- **The locality and the covariance of the configuration of a walk** (see the module documentation): if `F'` is on the bonds of `Y` the transform of `F` by `s`, which is
constant on the blocks, the configuration for `F'` at the transform of `Z`, cut off to `Y`, is on the bonds of `Y` the transform of that for `F` at `Z`. -/
theorem IsMovedMinimiser.movedField_cutAd (hRM : 2 * S.L ≤ 27 * S.L ^ P.eMc) (hWL : (D.boundarySeq P Y n hn).ContainsLayerBlocks Y)
    (hW : (D.boundarySeq P Y n hn).ContainsΩOneBonds Y) {B₃ : ℝ} (hM : MinimalOrbit P.hr (D.boundarySeq P Y n hn) Y P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v)
    (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r S.L) (hY : (S.cells (n + 1) hn).IsUnion Y) (hΩ1 : (D.boundarySeq P Y n hn).Ω 1 ⊆ Y)
    (hΩ2 : (D.boundarySeq P Y n hn).Ω (n + 2) = ∅) {F F' : GField G S.size} {c C : ℝ} (hc0 : 0 < c)
    {𝒜 𝒜' : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {w w' : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN}
    (h : IsMovedMinimiser D P Y n hn F c C 𝒜 w) (h' : IsMovedMinimiser D P Y n hn F' c C 𝒜' w') (s : Site S.size → G.carrier)
    (hs : ∀ x ∈ Y, s (D.stepCentre n hn x) = s x) (hF : EqOnBondsIn Y F' (F.gauge s)) {Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat}
    (hZ : ∀ μ x, Z μ x ∈ G.lieC) (hZn : ‖Z‖ < c * ((S.L : ℝ) ^ (n + 1))⁻¹) {μ : Fin 4} {x : Site S.size} (hx : x ∈ Y) (hx' : x + unit _ μ ∈ Y) :
    D.movedField P Y n hn F' 𝒜' w' (cutAd Y s Z) μ (x.cast D.size_eq_N0) =
      (s x : GLN) * D.movedField P Y n hn F 𝒜 w Z μ (x.cast D.size_eq_N0) * (s (x + unit _ μ) : GLN)⁻¹ := by
  have hG := P.hG
  -- the links are holomorphic
  have han : ∀ {F : GField G S.size} {𝒜 : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
      {w : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN}, IsMovedMinimiser D P Y n hn F c C 𝒜 w →
      ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ μ x, Z μ x ∈ G.lieC) → ‖Z‖ < c * ((S.L : ℝ) ^ (n + 1))⁻¹ → ∀ μ x,
        AnalyticAt ℂ (fun Z => ((D.movedField P Y n hn F 𝒜 w Z μ x : GLN) : Mat)) Z := fun {F 𝒜 w} h Z hZ hZn μ x => by
    obtain ⟨h1, h2, -⟩ := h.moved Z hZ c hc0 le_rfl hZn
    have h3 := (RelativeAverage.moveC_analyticAt (((D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn F)
      (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)).extend 1).toConfig.cast D.size_eq_N0) (aC D.toSeqDom • 𝒜 Z) μ x).comp_of_eq (h1.fun_const_smul (c := aC D.toSeqDom)) rfl
    exact ((h2 x).fun_mul h3).fun_mul (RetainedUnit.units_inv_analyticAt (fun Z => w Z (x + unit _ μ)) (h2 _))
  obtain ⟨δ, hδ, hr⟩ := h.real
  obtain ⟨δ', hδ', hr'⟩ := h'.real
  have hρ : 0 < c * ((S.L : ℝ) ^ (n + 1))⁻¹ := mul_pos hc0 (inv_pos.2 (pow_pos (by exact_mod_cast S.L_pos) _))
  -- the real forms
  have hreal : ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ μ x, Z μ x ∈ G.lie) → ‖Z‖ < min (min δ δ') (c * ((S.L : ℝ) ^ (n + 1))⁻¹) →
      D.movedField P Y n hn F' 𝒜' w' (cutAd Y s Z) μ (x.cast D.size_eq_N0) =
        (s x : GLN) * D.movedField P Y n hn F 𝒜 w Z μ (x.cast D.size_eq_N0) * (s (x + unit _ μ) : GLN)⁻¹ := fun Z hZ hZn => by
    obtain ⟨F₁, hF₁, hF₁v⟩ := exists_field_moveC F hZ
    obtain ⟨F₂, hF₂, hF₂v⟩ := exists_field_moveC F' (cutAd_mem_lie Y s hZ)
    obtain ⟨g1, g2⟩ := hr Z hZ (hZn.trans_le ((min_le_left _ _).trans (min_le_left _ _))) F₁ hF₁
    obtain ⟨-, g3⟩ := hr' _ (cutAd_mem_lie Y s hZ) ((norm_cutAd_le Y s Z).trans_lt (hZn.trans_le ((min_le_left _ _).trans (min_le_right _ _)))) F₂ hF₂
    have hFF : EqOnBondsIn Y F₂ (F₁.gauge s) := fun b hb => by
      obtain ⟨hb1, hb2⟩ := mem_bondsIn.1 hb
      refine Subtype.ext ((hF₂v b.1 b.2).trans ?_)
      rw [cutAd_apply hb1 hb2, ← Ad_smul, RelativeAverage.expU_Ad, congrArg (Subtype.val) (hF b hb)]
      change _ = (s b.2 : GLN) * (F₁ b.1 b.2 : GLN) * (s (b.2 + unit _ b.1) : GLN)⁻¹
      rw [hF₁v]
      change (s b.2 : GLN) * _ * (s b.2 : GLN)⁻¹ * ((s b.2 : GLN) * (F b.1 b.2 : GLN) * (s (b.2 + unit _ b.1) : GLN)⁻¹) = _
      group
    have hTM := transportedMinimiser_gauge_of_eqOnBondsIn hRM hWL hW hM ha₁ ha₀ hc hY hΩ1 hΩ2 s hFF g1
    let b : bondsIn Y := ⟨(μ, x), mem_bondsIn.2 ⟨hx, hx'⟩⟩
    have k1 := congrFun g2 (bondsInEquiv (D.boundarySeq P Y n hn).toSeqDom (D.boundarySeq P Y n hn).size_eq_N0 Y b)
    have k2 := congrFun g3 (bondsInEquiv (D.boundarySeq P Y n hn).toSeqDom (D.boundarySeq P Y n hn).size_eq_N0 Y b)
    rw [SupportField.toSupported_bondsInEquiv] at k1 k2
    refine k2.trans ?_
    rw [hTM]
    change (s (D.stepCentre n hn x) : GLN) * _ * (s (D.stepCentre n hn (x + unit _ μ)) : GLN)⁻¹ = _
    rw [hs x hx, hs _ hx']
    exact congrArg (fun q => (s x : GLN) * q * (s (x + unit _ μ) : GLN)⁻¹) k1.symm
  -- the complex forms
  refine Units.ext (Matrix.ext fun i j => ?_)
  have hent : ∀ {f : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Mat} {Z}, AnalyticAt ℂ f Z → AnalyticAt ℂ (fun Z => f Z i j) Z := fun {f Z} hf =>
    ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).analyticAt _).comp hf
  refine eq_of_real_forms_near (f := fun Z => ((D.movedField P Y n hn F' 𝒜' w' (cutAd Y s Z) μ (x.cast D.size_eq_N0) : GLN) : Mat) i j)
    (g := fun Z => (((s x : GLN) * D.movedField P Y n hn F 𝒜 w Z μ (x.cast D.size_eq_N0) * (s (x + unit _ μ) : GLN)⁻¹ : GLN) : Mat) i j) hG
    (lt_min (lt_min hδ hδ') hρ) (min_le_right _ _) (fun Z hZ hZn => hent ?_) (fun Z hZ hZn => hent ?_) (fun Z hZ hZn => ?_) hZ hZn
  · exact (han h' _ (cutAd_mem_lieC hG Y s hZ) ((norm_cutAd_le Y s Z).trans_lt hZn) μ _).comp_of_eq (cutAd_analyticAt Y s Z) rfl
  · exact (analyticAt_const.fun_mul (han h Z hZ hZn μ _)).fun_mul analyticAt_const
  · exact congrArg (fun q : GLN => (q : Mat) i j) (hreal Z hZ hZn)

end WilsonLoop

end CoreLean

end
