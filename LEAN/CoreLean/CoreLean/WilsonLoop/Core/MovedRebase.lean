module

public import CoreLean.WilsonLoop.Core.MovedPath
public import CoreLean.WilsonLoop.Core.StepTransportGauge

/-!
# The configurations and the transports of the walks for two representations of one configuration

Core, `lem:component-weight`(iv), (v). A complex configuration near a gauge field has many representations `𝐔 = e^{iZ}F` with a gauge field `F`. The configuration of
a walk (`IsMovedMinimiser`) and the transports `τ_x(𝐔)` are formed with `F` and `Z`. Here it is proved that they depend on `𝐔` only, and that a gauge transformation `s`
of the sites with values in `G` acts on them through its values at the centres of the blocks: along holomorphic families `Z(ζ)`, `Z'(ζ)`, which are real at real `ζ` near `0`
and for which `e^{iZ'(ζ)}F'` is there the transform of `e^{iZ(ζ)}F`, the configurations and the transports correspond at every `ζ`.

* `eqOn_of_eventually_real`: the identity theorem for equalities at the real points near `0`.
* `IsMovedMinimiser.movedField_rebase`: the configurations of the walks.
* `exists_cStepTransport_rebase`: the transports.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks CubeGrid DomainSeq SeqDom SequenceAverages SequenceIndex MultiscaleAverages SequenceOperators PairConcrete RetainedGauge RetainedVariational WalkLocal
  BlockFormDirichlet

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Two holomorphic matrix functions on a connected open set which agree at the real points near `0` agree.** -/
theorem eqOn_of_eventually_real {O : Set ℂ} (hO : IsPreconnected O) (h0 : (0 : ℂ) ∈ O) {f g : ℂ → Mat} (hf : AnalyticOnNhd ℂ f O) (hg : AnalyticOnNhd ℂ g O)
    (h : ∀ᶠ t : ℝ in 𝓝 0, f t = g t) : EqOn f g O := by
  refine hf.eqOn_of_preconnected_of_frequently_eq hg hO h0 ?_
  have h1 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 ((0 : ℝ) : ℂ)) := Complex.continuous_ofReal.tendsto 0
      rw [Complex.ofReal_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun h => ht (Complex.ofReal_eq_zero.1 h)
  exact h1.frequently (h.filter_mono nhdsWithin_le_nhds).frequently

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

section Moved

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R} {P : BoundaryNumbers G S e R} {Y : Finset (Site S.size)} {n : ℕ} {hn : n + 1 ≤ S.k}

variable (D P Y n hn) in
/-- **The fields on the way from `F` to `e^{iZ}F` have configurations of the walks**, after a gauge transformation. -/
def HasMovedPath (F : GField G S.size) (Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ F₁ : GField G S.size, (F₁.cast S.size_eq_nn).toConfig = AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (t • Z) →
    ∃ (g : Site S.size → G.carrier) (c' C' : ℝ) (𝒜' : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom))
      (w' : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN), 0 < c' ∧ IsMovedMinimiser D P Y n hn (F₁.gauge g) c' C' 𝒜' w'

/-- **`e^{iZ'}F'` is the transform of `e^{iZ}F` by `s`** on the bonds of `Y`. -/
def SameMoved (Y : Finset (Site S.size)) (s : Site S.size → G.carrier) (F F' : GField G S.size) (Z Z' : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) : Prop :=
  ∀ b ∈ bondsIn Y, expU (Complex.I • Z' b.1 (b.2.cast S.size_eq_nn)) * (F' b.1 b.2 : GLN) =
    (s b.2 : GLN) * (expU (Complex.I • Z b.1 (b.2.cast S.size_eq_nn)) * (F b.1 b.2 : GLN)) * (s (b.2 + unit _ b.1) : GLN)⁻¹

/-- **The configurations of the walks for two representations** (see the module documentation). -/
theorem IsMovedMinimiser.movedField_rebase (hRM : 2 * S.L ≤ 27 * S.L ^ P.eMc) (hWL : (D.boundarySeq P Y n hn).ContainsLayerBlocks Y)
    (hW : (D.boundarySeq P Y n hn).ContainsΩOneBonds Y) {B₃ : ℝ} (hM : MinimalOrbit P.hr (D.boundarySeq P Y n hn) Y P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v)
    (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r S.L) (hY : (S.cells (n + 1) hn).IsUnion Y) (hΩ1 : (D.boundarySeq P Y n hn).Ω 1 ⊆ Y)
    (hΩ2 : (D.boundarySeq P Y n hn).Ω (n + 2) = ∅) {F F' : GField G S.size} {c C : ℝ} (hc0 : 0 < c)
    {𝒜 𝒜' : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {w w' : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN} (h : IsMovedMinimiser D P Y n hn F c C 𝒜 w)
    (h' : IsMovedMinimiser D P Y n hn F' c C 𝒜' w') (s : Site S.size → G.carrier) {O : Set ℂ} (hO : IsPreconnected O) (h0 : (0 : ℂ) ∈ O)
    {Z Z' : ℂ → Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat} (hZa : AnalyticOnNhd ℂ Z O) (hZa' : AnalyticOnNhd ℂ Z' O)
    (hZ : ∀ ζ ∈ O, (∀ μ x, Z ζ μ x ∈ G.lieC) ∧ ‖Z ζ‖ < c * ((S.L : ℝ) ^ (n + 1))⁻¹) (hZ' : ∀ ζ ∈ O, (∀ μ x, Z' ζ μ x ∈ G.lieC) ∧ ‖Z' ζ‖ < c * ((S.L : ℝ) ^ (n + 1))⁻¹)
    (hreal : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ O ∧ (∀ μ x, Z t μ x ∈ G.lie) ∧ (∀ μ x, Z' t μ x ∈ G.lie) ∧ SameMoved Y s F F' (Z t) (Z' t) ∧
      HasMovedPath D P Y n hn F (Z t) ∧ HasMovedPath D P Y n hn F' (Z' t)) {ζ : ℂ} (hζ : ζ ∈ O) {μ : Fin 4} {x : Site S.size} (hx : (μ, x) ∈ bondsIn Y) :
    D.movedField P Y n hn F' 𝒜' w' (Z' ζ) μ (x.cast D.size_eq_N0) =
      (s (D.stepCentre n hn x) : GLN) * D.movedField P Y n hn F 𝒜 w (Z ζ) μ (x.cast D.size_eq_N0) * (s (D.stepCentre n hn (x + unit _ μ)) : GLN)⁻¹ := by
  refine Units.ext ?_
  refine eqOn_of_eventually_real (f := fun ζ => ((D.movedField P Y n hn F' 𝒜' w' (Z' ζ) μ (x.cast D.size_eq_N0) : GLN) : Mat))
    (g := fun ζ => (((s (D.stepCentre n hn x) : GLN) * D.movedField P Y n hn F 𝒜 w (Z ζ) μ (x.cast D.size_eq_N0) * (s (D.stepCentre n hn (x + unit _ μ)) : GLN)⁻¹ : GLN) : Mat))
    hO h0 (fun ζ hζ => ?_) (fun ζ hζ => ?_) ?_ hζ
  · exact (h'.movedField_analyticAt hc0 (hZ' ζ hζ).1 (hZ' ζ hζ).2 μ _).comp_of_eq (hZa' ζ hζ) rfl
  · exact (analyticAt_const.fun_mul ((h.movedField_analyticAt hc0 (hZ ζ hζ).1 (hZ ζ hζ).2 μ _).comp_of_eq (hZa ζ hζ) rfl)).fun_mul analyticAt_const
  filter_upwards [hreal] with t ⟨htO, hr, hr', hs, hp, hp'⟩
  refine congrArg Units.val ?_
  obtain ⟨F₁, hF₁, hF₁v⟩ := exists_field_moveC F hr
  obtain ⟨F₂, hF₂, hF₂v⟩ := exists_field_moveC F' hr'
  rw [h.movedField_eq_transportedMinimiser hRM hWL hW hM ha₁ ha₀ hc hY hΩ1 hΩ2 hc0 hr (hZ t htO).2 hp hF₁ hx,
    h'.movedField_eq_transportedMinimiser hRM hWL hW hM ha₁ ha₀ hc hY hΩ1 hΩ2 hc0 hr' (hZ' t htO).2 hp' hF₂ hx]
  -- the common field with regular data
  obtain ⟨g, c', C', 𝒜₁, w₁, -, hE⟩ := hp 1 (right_mem_Icc.2 zero_le_one) F₁ (by rw [one_smul]; exact hF₁)
  obtain ⟨δ, hδ, hrE⟩ := hE.exists_real
  obtain ⟨hreg, -⟩ := hrE 0 (fun _ _ => (GaugeGroup.lieSubmodule P.hG).zero_mem) (by rw [norm_zero]; exact hδ) (F₁.gauge g) (by
    funext μ x
    change _ = expU (Complex.I • (0 : Mat)) * _
    rw [smul_zero, expU_zero, one_mul])
  have e₁ : EqOnBondsIn Y F₁ ((F₁.gauge g).gauge fun y => (g y)⁻¹) := fun b _ => by
    refine Subtype.ext ?_
    change (F₁ b.1 b.2 : GLN) = ((g b.2)⁻¹ : GLN) * ((g b.2 : GLN) * (F₁ b.1 b.2 : GLN) * (g (b.2 + unit _ b.1) : GLN)⁻¹) * ((g (b.2 + unit _ b.1) : GLN)⁻¹)⁻¹
    group
  have e₂ : EqOnBondsIn Y F₂ ((F₁.gauge g).gauge fun y => s y * (g y)⁻¹) := fun b hb => by
    refine Subtype.ext ((hF₂v b.1 b.2).trans ((hs b hb).trans ?_))
    rw [← hF₁v]
    change _ = ((s b.2 : GLN) * (g b.2 : GLN)⁻¹) * ((g b.2 : GLN) * (F₁ b.1 b.2 : GLN) * (g (b.2 + unit _ b.1) : GLN)⁻¹) *
      ((s (b.2 + unit _ b.1) : GLN) * (g (b.2 + unit _ b.1) : GLN)⁻¹)⁻¹
    group
  rw [transportedMinimiser_gauge_of_eqOnBondsIn hRM hWL hW hM ha₁ ha₀ hc hY hΩ1 hΩ2 _ e₁ hreg,
    transportedMinimiser_gauge_of_eqOnBondsIn hRM hWL hW hM ha₁ ha₀ hc hY hΩ1 hΩ2 _ e₂ hreg]
  generalize D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn (F₁.gauge g)) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) (F₁.gauge g)) = X
  change ((s (D.stepCentre n hn x) : GLN) * (g (D.stepCentre n hn x) : GLN)⁻¹) * (X ⟨(μ, x), hx⟩ : GLN) *
      ((s (D.stepCentre n hn (x + unit _ μ)) : GLN) * (g (D.stepCentre n hn (x + unit _ μ)) : GLN)⁻¹)⁻¹ =
    (s (D.stepCentre n hn x) : GLN) * ((g (D.stepCentre n hn x) : GLN)⁻¹ * (X ⟨(μ, x), hx⟩ : GLN) * ((g (D.stepCentre n hn (x + unit _ μ)) : GLN)⁻¹)⁻¹) *
      (s (D.stepCentre n hn (x + unit _ μ)) : GLN)⁻¹
  group

end Moved

/-- **The transports for two representations** (see the module documentation), at a site `x` which is the centre of its block of the scale `n`. -/
theorem exists_cStepTransport_rebase (hG : G.LieInput) (hcx : G.carrier ≤ G.complexified) {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.𝔱 = TransportRule.mean S P.hr P.hG → ∀ {n : ℕ} (hn : n + 1 ≤ S.k) {F F' : GField G S.size} {W : Finset (Site S.size)} {a : ℝ}, 0 < a → a ≤ c →
      (S.cells (n + 1) hn).IsUnion W →
      (∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing n) ^ 2) →
      (∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F' (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing n) ^ 2) →
    ∀ s : Site S.size → G.carrier,
    ∀ x : Site S.size, (S.cells n (Nat.le_of_succ_le hn)).centre ((S.cells n (Nat.le_of_succ_le hn)).cubeOf x) = x →
      (∀ y, dinf x y ≤ 2 * S.L ^ (n + 1) → y ∈ W) → (x ∈ D.Ω (n + 1) → P.𝔱.chainStep P.hr F n x = 1) →
      (x ∈ D.Ω (n + 1) → P.𝔱.chainStep P.hr F' n x = 1) →
    ∀ {O : Set ℂ}, IsPreconnected O → (0 : ℂ) ∈ O → ∀ {Z Z' : ℂ → Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat}, AnalyticOnNhd ℂ Z O → AnalyticOnNhd ℂ Z' O →
      (∀ ζ ∈ O, (∀ μ x, Z ζ μ x ∈ G.lieC) ∧ ‖Z ζ‖ < c * ((S.L : ℝ) ^ n)⁻¹) → (∀ ζ ∈ O, (∀ μ x, Z' ζ μ x ∈ G.lieC) ∧ ‖Z' ζ‖ < c * ((S.L : ℝ) ^ n)⁻¹) →
      (∀ᶠ t : ℝ in 𝓝 0, (∀ μ x, Z t μ x ∈ G.lie) ∧ (∀ μ x, Z' t μ x ∈ G.lie) ∧ SameMoved W s F F' (Z t) (Z' t) ∧
        ∀ F₁ : GField G S.size, (F₁.cast S.size_eq_nn).toConfig = AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z t) →
          ∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F₁ (y, ν, σ) : ℝ) ≤ 2 * a * (S.spacing 0 / S.spacing n) ^ 2) →
      ∀ ζ ∈ O, D.cStepTransport n hn (AverageHolo.moveC (F'.cast S.size_eq_nn).toConfig (Z' ζ)) x =
        (s (D.stepCentre n hn x) : GLN) * D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ζ)) x * (s x : GLN)⁻¹ := by
  obtain ⟨c₁, K₁, hc₁, -, H₁⟩ := exists_cStepTransport_moved (N := N) hG hcx hr L
  obtain ⟨c₂, K₂, hc₂, -, H₂⟩ := exists_meanTrans_moved (N := N) hG hcx hr L
  refine ⟨min c₁ (c₂ / 2), lt_min hc₁ (half_pos hc₂), ?_⟩
  intro S hSL hmT e he R D P hPr hPt n hn F F' W a ha hac hWu hP hP' s x hxc hW hax hax' O hO h0 Z Z' hZa hZa' hZ hZ' hrl ζ hζ
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hac₁ := hac.trans (min_le_left _ _)
  have hac₂ : 2 * a ≤ c₂ := by linarith only [hac.trans (min_le_right _ _)]
  by_cases hx : x ∈ D.Ω (n + 1)
  swap
  · rw [cStepTransport, cStepTransport, ite_eq_right hx, ite_eq_right hx, mul_one, stepCentre_of_notMem hx, hxc, mul_inv_cancel]
  have hLn : (0 : ℝ) < ((S.L : ℝ) ^ n)⁻¹ := inv_pos.2 (pow_pos (by exact_mod_cast S.L_pos) _)
  have hxW : x ∈ W := hW x (by rw [dinf_self]; exact Nat.zero_le _)
  have han : ∀ (F : GField G S.size), (∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing n) ^ 2) →
      (x ∈ D.Ω (n + 1) → P.𝔱.chainStep P.hr F n x = 1) → ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, Z ρ z ∈ G.lieC) →
      ‖Z‖ < min c₁ (c₂ / 2) * ((S.L : ℝ) ^ n)⁻¹ → AnalyticAt ℂ (fun Z => ((D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z) x : GLN) : Mat)) Z :=
    fun F hP hax Z hZ hZn => (H₁ hSL hmT D P hPr hPt hn ha.le hac₁ hP x hW hax Z hZ c₁ hc₁ le_rfl
      (hZn.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hLn.le))).2.2
  obtain ⟨r', hr', hG', 𝔱, e', he', hle, hR, M', a₀, b₀⟩ := P
  dsimp only at hPr hPt hax hax' han
  subst hPr
  change 𝔱 = TransportRule.mean S hr' hG' at hPt
  subst hPt
  set y := (S.cells (n + 1) hn).cubeOf x with hy
  set z := (S.cells n hnk).cubeOf x with hz
  have hcells : S.bondCells hn ((0 : Fin 4), y) ⊆ W := fun v hv => by
    have h1 : Cubes.Near 1 y ((S.cells (n + 1) hn).cubeOf v) := by
      rcases Scales.mem_bondCells.1 hv with h | h
      · rw [h]; exact Cubes.near_refl _ _
      · rw [h]
        have h2 := RetainedSmallField.dinf_add_nsmul_unit_le y 1 (0 : Fin 4)
        rwa [one_smul] at h2
    have h2 := near_cubeOf_iff_dinf_centre_le.1 h1
    have h3 := near_cubeOf_iff_dinf_centre_le.1 (Cubes.near_refl 0 ((S.cells (n + 1) hn).cubeOf v))
    have h4 := dinf_triangle x ((S.cells (n + 1) hn).centre ((S.cells (n + 1) hn).cubeOf v)) v
    rw [dinf_comm v] at h3
    refine hW v ?_
    rw [S.cells_side _ hn] at h2 h3
    omega
  -- the transport of a gauge field
  have hreal : ∀ F₁ : GField G S.size, (∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F₁ (y, ν, σ) : ℝ) ≤ 2 * a * (S.spacing 0 / S.spacing n) ^ 2) →
      D.cStepTransport n hn (F₁.cast S.size_eq_nn).toConfig x = ((TransportRule.mean S hr hG).chainStep hr F₁ n x : GLN) := fun F₁ hF₁ => by
    rw [cStepTransport, ite_eq_left hx, TransportRule.chainStep_of_lt]
    exact (H₂ hSL hmT hn ((0 : Fin 4), y) (by positivity) hac₂ (fun z ν σ h => hF₁ z ν σ (h.trans hcells)) z
      (Or.inl (parent_cubeOf (Scales.cells_side_dvd_cells _ _ n.le_succ) x))).1
  refine Units.ext ?_
  refine eqOn_of_eventually_real (f := fun ζ => ((D.cStepTransport n hn (AverageHolo.moveC (F'.cast S.size_eq_nn).toConfig (Z' ζ)) x : GLN) : Mat))
    (g := fun ζ => (((s (D.stepCentre n hn x) : GLN) * D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z ζ)) x * (s x : GLN)⁻¹ : GLN) : Mat))
    hO h0 (fun ζ hζ => ?_) (fun ζ hζ => ?_) ?_ hζ
  · exact (han F' hP' hax' _ (hZ' ζ hζ).1 (hZ' ζ hζ).2).comp_of_eq (hZa' ζ hζ) rfl
  · exact (analyticAt_const.fun_mul ((han F hP hax _ (hZ ζ hζ).1 (hZ ζ hζ).2).comp_of_eq (hZa ζ hζ) rfl)).fun_mul analyticAt_const
  filter_upwards [hrl] with t ⟨hr₁, hr₂, hs, hpl⟩
  refine congrArg Units.val ?_
  obtain ⟨F₁, hF₁, hF₁v⟩ := exists_field_moveC F hr₁
  obtain ⟨F₂, hF₂, hF₂v⟩ := exists_field_moveC F' hr₂
  have hFF : EqOnBondsIn W F₂ (F₁.gauge s) := fun b hb => by
    refine Subtype.ext ((hF₂v b.1 b.2).trans ((hs b hb).trans ?_))
    rw [← hF₁v]
    rfl
  have hpl₁ := hpl F₁ hF₁
  have hpl₂ : ∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F₂ (y, ν, σ) : ℝ) ≤ 2 * a * (S.spacing 0 / S.spacing n) ^ 2 := fun y ν σ h => by
    rw [plaqDev_eq_of_eqOnBondsIn_gauge (V := F₁) s (p := (y, ν, σ)) fun b hb => congrArg Subtype.val (hFF b (bondsIn_mono h hb))]
    exact hpl₁ y ν σ h
  rw [← hF₁, ← hF₂, hreal F₁ hpl₁, hreal F₂ hpl₂, chainStep_mean_congr hr hG hn hWu hFF hxW, TransportRule.chainStep_gauge _ _ F₁ s hn x]
  change (s ((S.cells (n + 1) hn).centre y) : GLN) * _ * (s ((S.cells n hnk).centre z) : GLN)⁻¹ = _
  rw [hxc, stepCentre_of_mem hx]

end WilsonLoop

end CoreLean

end
