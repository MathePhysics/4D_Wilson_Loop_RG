module

public import CoreLean.WilsonLoop.Core.RangedArgPotential
public import CoreLean.WilsonLoop.Core.SecondFamilyPotentials
public import CoreLean.WilsonLoop.Core.StepArgExplicit
public import CoreLean.WilsonLoop.Core.OldTermFunctions

@[expose] public section

/-!
# The potentials of the pairs in the layers at the arguments of a step

Core, `prop:localised-action`(vi), `cor:second-family-pairs`, `prop:inner-pairs`. The potentials of (vi) are functions of a pair on `Y^∼` with the
representation of that clause. For arguments `x` of a step this pair is the restriction of `(e^{iaA'}U, D^*_UK + D_Uψ + p)` to `Y^∼` (`RepArgs.layerPair`): its gauge
field has values in `G` on the whole torus, the equation of its second entry holds at every bond, and the bounds (a)–(c) are those of a step's argument on `Y^∼ ∩ W` and
`Y ∩ W` (`IsStepArg.layerRep`). Two arguments of related pairs correspond on the bonds of `D` only; if `Y ∩ W ⊂ D`, then their pairs on `Y^∼` agree on `Y` in the
support, and the value of the potential is the same (`isArgPotential_layer`).

* `RepArgs.layerPair`, `IsStepArg.layerRep`.
* `Rel.agreeOnSupport`, `RealPair.realOnSupport`: related and real pairs in the support.
* `IsLayerArg`: the arguments at which the potential of a domain is formed.
* `isArgPotential_layer`: a function with the bound, the invariance, and the holomorphy of (vi) is a potential of the arguments.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Pair

variable {S : SeqDom} {Z Y Yt : Set (Tor (ellT S.L S.mT))} {W : Set (Site (SequenceAverages.N0 S))} {x x' : RepArgs N (SequenceAverages.N0 S) j}

/-- **The pair of the arguments on `Z`**: the restriction of `(e^{iaA'}U, D^*_UK + D_Uψ + p)`. -/
def RepArgs.layerPair (x : RepArgs N (SequenceAverages.N0 S) j) (Z : Set (Tor (ellT S.L S.mT))) : RetainedSmallField.PairOn (N := N) S Z :=
  (restrictSupport S (RetainedSmallField.fineSet S Z) (x.config (PairConcrete.aC S)), fun b => x.current (PairConcrete.aC S) b.val.1 b.val.2)

omit [NeZero N] in
theorem RepArgs.pairConfig_layerPair {μ : Fin 4} {y : Site (SequenceAverages.N0 S)} (h : S.ef y ∈ Z) (h' : S.ef (y + unit _ μ) ∈ Z) :
    pairConfig S (x.layerPair Z) μ y = x.config (PairConcrete.aC S) μ y := configValue_on S _ ⟨h, h'⟩

omit [NeZero N] in
theorem RepArgs.formValue_layerPair {μ : Fin 4} {y : Site (SequenceAverages.N0 S)} (h : S.ef y ∈ Z) (h' : S.ef (y + unit _ μ) ∈ Z) :
    formValue S Z (x.layerPair Z).2 μ y = x.current (PairConcrete.aC S) μ y := formValue_on S _ ⟨h, h'⟩

variable {Y₀ D : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {u s : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

omit [NeZero N] in
/-- An interior bond of the support with both ends in `Y` is an inner bond of `D`, if `D` contains the points of `Z ∩ W` and `Z` the neighbours of `Y`. -/
theorem mem_innerBondsIn_of_support (hZ : ∀ μ ν y, S.ef y ∈ Y → S.ef (y + unit _ μ) ∈ Y → PlaqIn (RetainedSmallField.fineSet S Z) μ ν y ∧
      PlaqIn (RetainedSmallField.fineSet S Z) μ ν (y - unit _ ν)) (hD : ∀ y, S.ef y ∈ Z → y ∈ W → y ∈ D)
    {μ : Fin 4} {y : Site (SequenceAverages.N0 S)} (h1 : S.ef y ∈ Y) (h2 : S.ef (y + unit _ μ) ∈ Y) (h : IsInteriorBond S W μ y) : (μ, y) ∈ innerBondsIn D := by
  refine RepArgs.mem_innerBondsIn_of_isInteriorBond ⟨⟨hD _ ?_ h.1.1, hD _ ?_ h.1.2⟩, fun ν hν => ?_⟩
  · exact (hZ μ μ y h1 h2).1.1
  · exact (hZ μ μ y h1 h2).1.2.1
  · obtain ⟨a1, a2⟩ := hZ μ ν y h1 h2
    obtain ⟨b1, b2⟩ := h.2 ν hν
    exact ⟨⟨hD _ a1.1 b1.1, hD _ a1.2.1 b1.2.1, hD _ a1.2.2.1 b1.2.2.1, hD _ a1.2.2.2 b1.2.2.2⟩,
      ⟨hD _ a2.1 b2.1, hD _ a2.2.1 b2.2.1, hD _ a2.2.2.1 b2.2.2.1, hD _ a2.2.2.2 b2.2.2.2⟩⟩

omit [NeZero N] in
/-- **Related arguments have pairs which agree in the support** after the gauge transformation. -/
theorem RepArgs.Rel.agreeOnSupport (h : x.Rel (PairConcrete.aC S) Y₀ D Rb u s x') (hYZ : Y ⊆ Z)
    (hZ : ∀ μ ν y, S.ef y ∈ Y → S.ef (y + unit _ μ) ∈ Y → PlaqIn (RetainedSmallField.fineSet S Z) μ ν y ∧ PlaqIn (RetainedSmallField.fineSet S Z) μ ν (y - unit _ ν))
    (hD : ∀ y, S.ef y ∈ Z → y ∈ W → y ∈ D) : AgreeOnSupport S W Y (RetainedSmallField.gaugePair S u (x.layerPair Z)) (x'.layerPair Z) := by
  refine ⟨fun μ y h1 h2 h3 h4 => ?_, fun μ y h1 h2 h3 => ?_⟩
  · refine (pairConfig_gaugePair (S := S) (x.layerPair Z) u (c := (μ, y)) ⟨hYZ h1, hYZ h2⟩).trans (Eq.trans ?_ (RepArgs.pairConfig_layerPair (hYZ h1) (hYZ h2)).symm)
    refine Eq.trans ?_ (h.U (μ, y) (mem_bondsIn.2 ⟨hD _ (hYZ h1) h3, hD _ (hYZ h2) h4⟩)).symm
    exact congrArg (fun V => u y * V * (u (y + unit _ μ))⁻¹) (RepArgs.pairConfig_layerPair (x := x) (hYZ h1) (hYZ h2))
  · refine Eq.trans ?_ (RepArgs.formValue_layerPair (hYZ h1) (hYZ h2)).symm
    refine (formValue_on S _ ⟨hYZ h1, hYZ h2⟩).trans (Eq.trans ?_ (h.J (μ, y) (mem_innerBondsIn_of_support hZ hD h1 h2 h3)).symm)
    exact congrArg (Ad (u y)) (RepArgs.formValue_layerPair (x := x) (hYZ h1) (hYZ h2))

omit [NeZero N] in
theorem RepArgs.RealPair.realOnSupport (h : x.RealPair G (PairConcrete.aC S) Y₀ D Rb) (hYZ : Y ⊆ Z)
    (hZ : ∀ μ ν y, S.ef y ∈ Y → S.ef (y + unit _ μ) ∈ Y → PlaqIn (RetainedSmallField.fineSet S Z) μ ν y ∧ PlaqIn (RetainedSmallField.fineSet S Z) μ ν (y - unit _ ν))
    (hD : ∀ y, S.ef y ∈ Z → y ∈ W → y ∈ D) : RealOnSupport G S W Y (x.layerPair Z) where
  fst μ y h1 h2 h3 h4 := by
    rw [RepArgs.pairConfig_layerPair (hYZ h1) (hYZ h2)]
    exact h.U (μ, y) (mem_bondsIn.2 ⟨hD _ (hYZ h1) h3, hD _ (hYZ h2) h4⟩)
  snd μ y h1 h2 h3 := by
    rw [RepArgs.formValue_layerPair (hYZ h1) (hYZ h2)]
    exact h.J (μ, y) (mem_innerBondsIn_of_support hZ hD h1 h2 h3)

/-- **The bounds of the second entry read the gauge field on the bonds of the set only.** -/
theorem localSizeAt_congr {X : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)} {βd γ₀ : ℝ} (hβ : 0 ≤ βd)
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (hUV : ∀ μ y, y ∈ bondsOf (RetainedSmallField.fineSet S X) μ → V μ y = U μ y) (h : LocalSizeAt X U βd γ₀ K ψ p) : LocalSizeAt X V βd γ₀ K ψ p := by
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := h x hx
  refine ⟨h1, (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans h2, h3, (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans h4, h5⟩
  · exact holderNormOn_mono S.Lpos le_rfl hβ fun i y y' γ h _ hd hγ =>
      ⟨h, hol_of_pairBox S (squareOffsets_nonempty _ _) (by simp [squareOffsets]) hγ (fourD1_lt S (S.toDomSeq.sc_le _) hd) h.2.2 hUV⟩
  · exact holderNormOn_mono S.Lpos le_rfl hβ fun i y y' γ h _ hd hγ =>
      ⟨h, hol_of_pairBox S siteOffsets_nonempty (by simp [siteOffsets]) hγ (fourD1_lt S (S.toDomSeq.sc_le _) hd) h.2 hUV⟩

/-- **The plaquettes at a bond of a union of cubes of `π_n` lie in its neighbourhood.** -/
theorem plaqsIn_tilde {n : ℕ} (hn : n ≤ S.k) (hM : 1 ≤ S.mM) (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y) (μ ν : Fin 4) {y : Site (SequenceAverages.N0 S)}
    (h1 : S.ef y ∈ Y) (h2 : S.ef (y + unit _ μ) ∈ Y) :
    PlaqIn (RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Y)) μ ν y ∧
      PlaqIn (RetainedSmallField.fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Y)) μ ν (y - unit _ ν) := by
  have ha := SequenceAverages.a0_pos S
  have hside : SequenceAverages.a0 S < gridSide S (S.L ^ S.mM) n := by
    unfold gridSide
    have h1 : (3 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast (S.three_le_L.trans (Nat.le_self_pow (by omega) S.L) : 3 ≤ S.L ^ S.mM)
    have h2 : SequenceAverages.a0 S ≤ sp S.L S.k n := by
      have := S.sp_mono (Nat.zero_le n)
      simpa [sp, SequenceAverages.a0] using this
    exact (lt_mul_of_one_lt_left ha (by norm_num : (1 : ℝ) < 3)).trans_le (mul_le_mul h1 h2 ha.le (by positivity))
  have hback : ∀ z, S.ef z ∈ Y → S.ef (z - unit _ ν) ∈ tilde S (gridSide S (S.L ^ S.mM) n) Y := fun z hz =>
    mem_tilde_of_near S (gridSide_pos S S.mM n) (Nat.pos_of_ne_zero (NeZero.ne (scaleCells S n))) (by rw [mul_comm]; exact (scale_period S hn).symm) hY hz (by
      have h3 := support_neighbor_dist S (z - unit _ ν) ν
      rw [sub_add_cancel, dist_comm] at h3
      exact h3.trans_lt hside)
  have hP := plaqIn_tilde hn hM hY h1 μ ν
  refine ⟨hP, hback y h1, ?_, ?_, ?_⟩
  · change S.ef (y - unit _ ν + unit _ μ) ∈ tilde S (gridSide S (S.L ^ S.mM) n) Y
    rw [sub_add_eq_add_sub]
    exact hback _ h2
  · change S.ef (y - unit _ ν + unit _ ν) ∈ tilde S (gridSide S (S.L ^ S.mM) n) Y
    rw [sub_add_cancel]
    exact hP.1
  · change S.ef (y - unit _ ν + unit _ μ + unit _ ν) ∈ tilde S (gridSide S (S.L ^ S.mM) n) Y
    rw [sub_add_eq_add_sub, sub_add_cancel]
    exact hP.2.1

omit [NeZero N] in
/-- The bounds of the gauge field of a step's argument in the units of the layers. -/
theorem IsStepArg.baseFieldBounds {βd t n' γ₀ : ℝ} {U : Config N (SequenceAverages.N0 S)} {A' p : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)} (h : IsStepArg hG S Yt Y βd t n' γ₀ U A' K ψ p) (ht : 0 ≤ t) :
    WalkLocal.RetainedBaseFieldBounds (S := S) hG (RetainedSmallField.fineSet S Yt) U t := by
  intro i hi
  have hle : ∀ y, y ∈ S.toDomSeq.Ω i → sp S.L S.k i ≤ vectorBlockSpacing S y := fun y hy => by
    rw [vectorBlockSpacing_eq_sp]
    exact S.sp_mono ((Blocks.DomSeq.mem_iff _ y i).1 hy)
  have hs := Lattices.sp_pos (k := S.k) S.Lpos i
  have ha := SequenceAverages.a0_pos S
  refine ⟨fun μ ν y hP => ?_, fun μ y hy hy' h6 => ?_⟩
  · have h1 := hle y hP.1.2
    rcases eq_or_ne μ ν with rfl | hμν
    · rw [LatticePaths.plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    · refine (h.plaq μ ν y hμν ⟨hP.1.1, hP.2.1.1, hP.2.2.1.1, hP.2.2.2.1⟩).trans (mul_le_mul_of_nonneg_left ?_ ht)
      exact pow_le_pow_left₀ (div_nonneg ha.le (hs.le.trans h1)) (div_le_div_of_nonneg_left ha.le hs h1) 2
  · have hI : IsInteriorBond S (RetainedSmallField.fineSet S Yt) μ y := ⟨⟨hy.1, hy'.1⟩, fun ν hν =>
      ⟨RetainedSmallField.plaqIn_swap (h6 ν hν).1, RetainedSmallField.plaqIn_swap (h6 ν hν).2⟩⟩
    refine (le_div_iff₀' (pow_pos hs 3)).2 ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le (hle y hy.2) 3) (norm_nonneg _)).trans (h.current μ y hI))

end Pair

section Layer

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {Y : Set 𝒢.Tr} {t n' γ₀ : ℝ}

/-- **The pair of a step's arguments on `Y^∼` has the representation of `prop:localised-action`(vi).** -/
theorem IsStepArg.layerRep (hle : G.carrier ≤ G.complexified) (ht : 0 ≤ t)
    {x : RepArgs N (SequenceAverages.N0 𝒢.S) j} (hb : x.IsBase G) (hl : x.LieForms G)
    (h : IsStepArg hG 𝒢.S (tilde 𝒢.S 𝒢.side Y ∩ latSupport 𝒢.S 𝒢.Wp) (tilde 𝒢.S 𝒢.side Y ∩ latSupport 𝒢.S 𝒢.Wp) 𝒢.Q.βd t n' γ₀ x.U x.A x.K x.ψ x.p) :
    𝒢.LayerRep Y t n' γ₀ (x.layerPair (tilde 𝒢.S 𝒢.side Y)) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) x.U) x.A x.K x.ψ x.p := by
  have hYt : Y ⊆ tilde 𝒢.S 𝒢.side Y := Set.subset_union_left
  have hUV := fun μ y (hy : y ∈ bondsOf (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) μ) =>
    supportedConfigValue_restrict_apply (S := 𝒢.S) (tilde 𝒢.S 𝒢.side Y) x.U μ y hy
  have hUW := fun μ y (hy : y ∈ bondsOf (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y ∩ latSupport 𝒢.S 𝒢.Wp)) μ) => hUV μ y ⟨hy.1.1, hy.2.1⟩
  refine ⟨fun b => hb.U_mem _ _, fun b => hl.1 _ _, fun b => ?_, fun b => ?_, ?_, fun y hy => ?_, hb.K_mem, hb.ψ_mem, hl.2, hb.skew, fun b hb' => ?_, ?_⟩
  · have hU := fun μ z => hle (hb.U_mem μ z)
    exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (WalkFamilies.Ds2_mem_lieC hG _ hU hb.K_mem b.val.1 b.val.2)
      (WilsonLoop.D0_mem_lieC hG _ hU hb.ψ_mem b.val.1 b.val.2)) (hl.2 b.val.1 b.val.2)
  · show moveC x.U (PairConcrete.aC 𝒢.S • x.A) b.val.1 b.val.2 = _
    show expU (Complex.I • (PairConcrete.aC 𝒢.S • x.A b.val.1 b.val.2)) * _ = _
    rw [smul_smul]
    rfl
  · exact retainedBaseFieldBounds_congr (h.baseFieldBounds ht) hUW
  · have k := h.vector y ⟨hYt hy.1, hy.2⟩
    refine ⟨k.1, fun μ ν hP => le_of_eq_of_le ?_ (k.2 μ ν ⟨⟨hYt hP.1.1, hP.1.2⟩, ⟨hYt hP.2.1.1, hP.2.1.2⟩, ⟨hYt hP.2.2.1.1, hP.2.2.1.2⟩, ⟨hYt hP.2.2.2.1, hP.2.2.2.2⟩⟩)⟩
    refine congrArg (fun r => vectorBlockSpacing 𝒢.S y * ‖fun μ => x.A μ y‖ + vectorBlockSpacing 𝒢.S y ^ 2 * ‖r‖) ?_
    simp only [Transports.gradU, Dfw, hUV μ y ⟨hYt hP.1.1, hYt hP.2.1.1⟩]
  · have h1 := RepArgs.mem_innerBondsIn_of_isInteriorBond (W := (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)).toFinset) (μ := b.val.1) (y := b.val.2)
      (by rw [Set.coe_toFinset]; exact WalkFamilies.isInteriorBond_mono (preimage_mono (Set.inter_subset_left.trans hYt)) hb')
    have h2 : EqOnBondsIn (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)).toFinset x.U
        (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y))
          (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) x.U)) := fun c hc =>
      (hUV c.1 c.2 ⟨Set.mem_toFinset.1 (mem_bondsIn.1 hc).1, Set.mem_toFinset.1 (mem_bondsIn.1 hc).2⟩).symm
    exact congrArg (· + x.p b.val.1 b.val.2) (congrArg₂ (· + ·) (Ds2_congr _ h2 _ h1) (D0_congr _ h2 _ (innerBondsIn_subset_bondsIn _ h1)))
  · exact localSizeAt_congr 𝒢.Q.βd_pos.le hUW h.second

variable {Vq : RetainedSmallField.PairOn (N := N) 𝒢.S Y → 𝒢.Fld → ℂ} {g εf b : ℝ}

/-- The holomorphy of (vi) in parameters of a finite-dimensional space. -/
theorem analyticOnNhd_layer {𝒜 : RetainedSmallField.PairOn (N := N) 𝒢.S (tilde 𝒢.S 𝒢.side Y) → SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) N → Prop} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (h : ∀ (m : ℕ) (O : Set (Fin m → ℂ)), IsOpen O → ∀ (U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) N)
      (q' : (Fin m → ℂ) → RetainedSmallField.PairOn (N := N) 𝒢.S (tilde 𝒢.S 𝒢.side Y)) (A' : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S))
      (K : (Fin m → ℂ) → Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : (Fin m → ℂ) → Form0 N (SequenceAverages.N0 𝒢.S))
      (p : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S)) (A : (Fin m → ℂ) → 𝒢.Fld),
      AnalyticOnNhd ℂ A' O → AnalyticOnNhd ℂ K O → AnalyticOnNhd ℂ ψ O → AnalyticOnNhd ℂ p O → AnalyticOnNhd ℂ A O →
      (∀ z ∈ O, 𝒜 (q' z) U) → (∀ z ∈ O, 𝒢.LayerRep Y t n' γ₀ (q' z) U (A' z) (K z) (ψ z) (p z) ∧ 𝒢.IsField g εf (A z)) →
      AnalyticOnNhd ℂ (fun z => Vq (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' z)) (A z)) O)
    {O : Set E} (hO : IsOpen O) (U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) N)
    (q' : E → RetainedSmallField.PairOn (N := N) 𝒢.S (tilde 𝒢.S 𝒢.side Y)) (A' : E → Form1 N (SequenceAverages.N0 𝒢.S)) (K : Form2 N (SequenceAverages.N0 𝒢.S))
    (ψ : Form0 N (SequenceAverages.N0 𝒢.S)) (p : E → Form1 N (SequenceAverages.N0 𝒢.S)) (A : E → 𝒢.Fld) (h1 : AnalyticOnNhd ℂ A' O) (h2 : AnalyticOnNhd ℂ p O)
    (h3 : AnalyticOnNhd ℂ A O) (h0 : ∀ z ∈ O, 𝒜 (q' z) U)
    (h4 : ∀ z ∈ O, 𝒢.LayerRep Y t n' γ₀ (q' z) U (A' z) K ψ (p z) ∧ 𝒢.IsField g εf (A z)) :
    AnalyticOnNhd ℂ (fun z => Vq (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' z)) (A z)) O := by
  let L : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := (Module.finBasis ℂ E).equivFunL
  have hL : ∀ {F : Type _} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F}, AnalyticOnNhd ℂ f O → AnalyticOnNhd ℂ (f ∘ L.symm) (L.symm ⁻¹' O) :=
    fun hf => hf.comp (L.symm.analyticOnNhd _) fun _ hz => hz
  have h5 := h _ (L.symm ⁻¹' O) (hO.preimage L.symm.continuous) U (q' ∘ L.symm) (A' ∘ L.symm) (fun _ => K) (fun _ => ψ) (p ∘ L.symm) (A ∘ L.symm) (hL h1)
    analyticOnNhd_const analyticOnNhd_const (hL h2) (hL h3) (fun z hz => h0 _ hz) fun z hz => h4 _ hz
  intro z hz
  have h6 : AnalyticAt ℂ ((fun w => Vq (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y ((q' ∘ L.symm) w)) ((A ∘ L.symm) w)) ∘ L) z :=
    AnalyticAt.comp (h5 (L z) (by show L.symm (L z) ∈ O; rwa [L.symm_apply_apply])) (L.analyticAt z)
  refine h6.congr (Filter.Eventually.of_forall fun w => ?_)
  show Vq (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' (L.symm (L w)))) (A (L.symm (L w))) = _
  rw [L.symm_apply_apply]

variable {Y₀ D : Finset (Site (SequenceAverages.N0 𝒢.S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S))} {An : Finset (Site (SequenceAverages.N0 𝒢.S))}
  {f : ScaleForms N (SequenceAverages.N0 𝒢.S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)} {a : RepArgs N (SequenceAverages.N0 𝒢.S) j → Fd N 𝒢.S n}
  {R : Set (Bd 𝒢.S n)} {t₁ : ℝ}

variable (𝒢) in
/-- **The arguments at which the potential of a domain `Y` of the layers is formed**, with a field `a`: the bounds of a step's argument on `Y^∼ ∩ W`; the
set `D`, on which related arguments correspond, contains the sites of `Y^∼ ∩ W`; and `B + a(x)` is a field of the step for every real `B` on the bonds of `R` with
`‖B(b)‖ < t₁`. -/
structure IsLayerArg (Y : Set 𝒢.Tr) (t n' γ₀ g εf : ℝ) (Y₀ D : Finset (Site (SequenceAverages.N0 𝒢.S))) (Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S)))
    (An : Finset (Site (SequenceAverages.N0 𝒢.S))) (f : ScaleForms N (SequenceAverages.N0 𝒢.S)) (𝒟 : Set (RepArgs N (SequenceAverages.N0 𝒢.S) j))
    (a : RepArgs N (SequenceAverages.N0 𝒢.S) j → Fd N 𝒢.S n) (R : Set (Bd 𝒢.S n)) (t₁ : ℝ) : Prop where
  field : IsFieldArg hG Y₀ D Rb An f 𝒟 a
  sites : ∀ y, 𝒢.S.ef y ∈ tilde 𝒢.S 𝒢.side Y → y ∈ 𝒢.Wp → y ∈ D
  bonds : R ⊆ 𝒢.bs
  arg : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G →
    IsStepArg hG 𝒢.S (tilde 𝒢.S 𝒢.side Y ∩ latSupport 𝒢.S 𝒢.Wp) (tilde 𝒢.S 𝒢.side Y ∩ latSupport 𝒢.S 𝒢.Wp) 𝒢.Q.βd t n' γ₀ x.U x.A x.K x.ψ x.p
  fld : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t₁, 𝒢.IsField g εf (B + a x)

/-- **A function with the bound, the invariance, and the holomorphy of (vi) is a potential of the arguments** (see the module documentation), at the fields `B + a(x)`
for a field `a` of the arguments. -/
theorem isArgPotential_layer {𝒜 : RetainedSmallField.PairOn (N := N) 𝒢.S (tilde 𝒢.S 𝒢.side Y) →
      SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) N → Prop} (hle : G.carrier ≤ G.complexified) (hM : 1 ≤ 𝒢.S.mM) (hY : IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) Y) (ht : 0 ≤ t)
    (h1 : ∀ q' U A' K ψ p, 𝒢.LayerRep Y t n' γ₀ q' U A' K ψ p → 𝒜 q' U → ∀ A, 𝒢.IsField g εf A →
      ‖Vq (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q') A‖ ≤ b ∧
      ∀ w : Site (SequenceAverages.N0 𝒢.S) → GLN, (∀ x, w x ∈ G.carrier) → RealOnSupport G 𝒢.S 𝒢.Wp Y q' ∨ (∀ x, w x = 1) →
        ∀ q'' U₂ A₂ K₂ ψ₂ p₂, 𝒢.LayerRep Y t n' γ₀ q'' U₂ A₂ K₂ ψ₂ p₂ → AgreeOnSupport 𝒢.S 𝒢.Wp Y (gaugePair 𝒢.S w q') q'' →
        Vq (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q'') (𝒢.adField w A) = Vq (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q') A)
    (h2 : ∀ (m : ℕ) (O : Set (Fin m → ℂ)), IsOpen O → ∀ (U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) N)
      (q' : (Fin m → ℂ) → RetainedSmallField.PairOn (N := N) 𝒢.S (tilde 𝒢.S 𝒢.side Y)) (A' : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S))
      (K : (Fin m → ℂ) → Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : (Fin m → ℂ) → Form0 N (SequenceAverages.N0 𝒢.S))
      (p : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S)) (A : (Fin m → ℂ) → 𝒢.Fld),
      AnalyticOnNhd ℂ A' O → AnalyticOnNhd ℂ K O → AnalyticOnNhd ℂ ψ O → AnalyticOnNhd ℂ p O → AnalyticOnNhd ℂ A O →
      (∀ z ∈ O, 𝒜 (q' z) U) → (∀ z ∈ O, 𝒢.LayerRep Y t n' γ₀ (q' z) U (A' z) (K z) (ψ z) (p z) ∧ 𝒢.IsField g εf (A z)) →
      AnalyticOnNhd ℂ (fun z => Vq (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' z)) (A z)) O)
    (h : IsLayerArg (𝒢 := 𝒢) Y t n' γ₀ g εf Y₀ D Rb An f 𝒟 a R t₁)
    (h𝒜 : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → 𝒜 (x.layerPair (tilde 𝒢.S 𝒢.side Y)) (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) x.U)) :
    IsArgPotential hG Y₀ D Rb An f 𝒟 R t₁ (fun x B => Vq (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (x.layerPair (tilde 𝒢.S 𝒢.side Y))) (B + a x)) b := by
  have hrep := fun x hx k1 k2 => IsStepArg.layerRep hle ht k1 k2 (h.arg x hx k1 k2)
  have hYt : Y ⊆ tilde 𝒢.S 𝒢.side Y := Set.subset_union_left
  have hZ := fun μ ν y h1 h2 => plaqsIn_tilde (S := 𝒢.S) (y := y) 𝒢.step.lt_k.le hM hY μ ν h1 h2
  refine ⟨fun x₀ O hO h₀ hz B hB => ?_, fun x hx k1 k2 B₀ hB₀ => ?_, fun x hx k1 k2 B hB => (h1 _ _ _ _ _ _ (hrep x hx k1 k2) (h𝒜 x hx k1 k2) _ (h.fld x hx k1 k2 B hB)).1,
    fun x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 B hB => ?_⟩
  · -- the holomorphy in the coordinates
    have hc := fun z => (⟨h₀.ofCoords z, RepArgs.lieForms_ofCoords (hG := hG) (x₀ := x₀) z⟩ : (x₀.ofCoords z).IsBase G ∧ (x₀.ofCoords z).LieForms G)
    refine analyticOnNhd_layer h2 hO (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) x₀.U)
      (fun z => (x₀.ofCoords z).layerPair (tilde 𝒢.S 𝒢.side Y)) (fun z => (x₀.ofCoords z).A) x₀.K x₀.ψ (fun z => (x₀.ofCoords z).p) (fun z => B + a (x₀.ofCoords z))
      (fun z _ => ?_) (fun z _ => ?_) (fun z hz' => analyticAt_const.fun_add (h.field.holo x₀ O hO h₀ hz z hz'))
      (fun z hz' => h𝒜 _ (hz z hz') (hc z).1 (hc z).2) fun z hz' => ⟨hrep _ (hz z hz') (hc z).1 (hc z).2, h.fld _ (hz z hz') (hc z).1 (hc z).2 B hB⟩
    · have hA0 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 𝒢.S) j => z.1) z := analyticAt_fst
      exact AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA0 μ) y)
    · have hp0 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 𝒢.S) j => z.2.1) z := analyticAt_fst.comp analyticAt_snd
      exact AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hp0 μ) y)
  · -- the continuity in the field: the function is holomorphic in the complex fields which vanish off `R`
    have hF₀ := h.fld x hx k1 k2 B₀ hB₀
    let ι : (Fin 4 → Site (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) → G.lieCSubmodule hG) → 𝒢.Fld := fun z μ y => if (μ, y) ∈ R then (z μ y : Mat) else 0
    have hι : AnalyticOnNhd ℂ (fun z => ι z + a x) Set.univ := fun z _ => by
      refine AnalyticAt.fun_add (AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ?_) analyticAt_const
      have h0 : AnalyticAt ℂ (fun w : Fin 4 → Site (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) → G.lieCSubmodule hG => w) z := analyticAt_id
      have h1 : AnalyticAt ℂ (fun w : Fin 4 → Site (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) → G.lieCSubmodule hG => (w μ y : Mat)) z :=
        ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h0 μ) y)
      by_cases h : (μ, y) ∈ R
      · exact h1.congr (Filter.Eventually.of_forall fun w => (ite_eq_left h).symm)
      · exact (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun w => (ite_eq_right h).symm)
    have hO : IsOpen {z | g * ‖ι z + a x‖ < εf} := isOpen_lt (continuous_const.mul (continuousOn_univ.1 hι.continuousOn).norm) continuous_const
    have h3 := analyticOnNhd_layer h2 hO (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) x.U)
      (fun _ => x.layerPair (tilde 𝒢.S 𝒢.side Y)) (fun _ => x.A) x.K x.ψ (fun _ => x.p) (fun z => ι z + a x) analyticOnNhd_const analyticOnNhd_const
      (fun z _ => hι z (Set.mem_univ z)) (fun _ _ => h𝒜 x hx k1 k2) fun z hz => ⟨hrep x hx k1 k2, fun μ y hμ => ?_, fun μ y => ?_, hz⟩
    · -- the restriction to the real fields
      let π : Fd N 𝒢.S n → Fin 4 → Site (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) → G.lieCSubmodule hG := fun B μ y => WalkFamilies.projC hG (B μ y)
      have hπ : Continuous π := continuous_pi fun μ => continuous_pi fun y => (WalkFamilies.projC hG).continuous.comp ((continuous_apply y).comp (continuous_apply μ))
      have hιπ : ∀ B ∈ SmallFd G R t₁, ι (π B) = B := fun B hB => funext fun μ => funext fun y => by
        by_cases h : (μ, y) ∈ R
        · exact (ite_eq_left h).trans (WalkFamilies.projC_of_mem hG (G.lie_subset_lieC (hB.1 μ y)))
        · exact (ite_eq_right h).trans (hB.2.1 μ y h).symm
      have h4 := (h3 (π B₀) (by show g * ‖ι (π B₀) + a x‖ < εf; rw [hιπ B₀ hB₀]; exact hF₀.small)).continuousAt.comp hπ.continuousAt
      refine h4.continuousWithinAt.congr (fun B hB => ?_) ?_
      · show _ = Vq _ (ι (π B) + a x)
        rw [hιπ B hB]
      · show _ = Vq _ (ι (π B₀) + a x)
        rw [hιπ B₀ hB₀]
    · have h5 := hF₀.supp μ y hμ
      rw [Pi.add_apply, Pi.add_apply, hB₀.2.1 μ y fun h' => hμ (h.bonds h'), zero_add] at h5
      rw [Pi.add_apply, Pi.add_apply, h5, add_zero]
      exact ite_eq_right fun h' => hμ (h.bonds h')
    · refine (G.lieCSubmodule hG).add_mem ?_ (h.field.mem x hx k1 k2 μ y)
      show (if (μ, y) ∈ R then (z μ y : Mat) else 0) ∈ G.lieCSubmodule hG
      split_ifs
      · exact (z μ y).2
      · exact (G.lieCSubmodule hG).zero_mem
  · -- related arguments
    have e : AdF (u ∘ SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) B + a x' = 𝒢.adField u (B + a x) := by
      rw [h.field.rel x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10]
      funext μ y
      exact (Ad_add _ _ _).symm
    show Vq _ (AdF (u ∘ SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) B + a x') = _
    rw [e]
    refine (h1 _ _ _ _ _ _ (hrep x hx k1 k3) (h𝒜 x hx k1 k3) _ (h.fld x hx k1 k3 B hB)).2 u k5 ?_ _ _ _ _ _ _ (hrep x' hx' k2 k4) (k10.agreeOnSupport hYt hZ h.sites)
    exact k7.elim (fun h' => Or.inr fun y => congrFun h' y) fun h' => Or.inl (h'.1.realOnSupport hYt hZ h.sites)

end Layer

end CoreLean.WilsonLoop

end
