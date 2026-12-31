module

public import CoreLean.WilsonLoop.Core.LinkSource
public import CoreLean.WilsonLoop.Core.SecondSourceBound

/-!
# The source of the second link

Core, `prop:chain-excess` (the proof, "The sources of the links"), `eq:chain-sources`, `eq:link-bounds`.

The source `S₂(x)` consists of the supremum of the field `𝒜` with its first differences, and of the supremum of the function `E` of the link, both with the kernel `e^{-½δd'(x,y)}`. The bounds at the sites and at the bonds are bounds by
the profile of the sources, and the kernel moves this profile from `y` to `x`.

* `Label.AreSmallOld.IsSecondSource.exponent_le_sourceProfile`: the exponents `E°` of the boxes.
* `Label.AreSmallOld.HasProfile.linkSource_le`: the source of the second link.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Cubes CubeGrid Blocks LatticePaths

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Y₁ Wp : Finset (Site C.size)} {Z : ℓ.ChainCentre G} {ρ₀ : ℕ → ℝ} {cb Cfl Cl e₃ Cς K ς c : ℝ} {B : FlowBase N C.toScales}
  {𝔄 y₃ 𝒜 : Form1 N C.size} {A : ℓ.ChainArguments N} {J : LinkArgument N C.toScales} {k₂ k₃ h h₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {χ₂ : Site C.size → ℝ}

/-- **The exponents of the boxes have the profile of the sources** (Core, `prop:second-configuration`(ii), (iii)): `E°` vanishes unless the bond has an end in the reduced region, which lies in the boxes, and on a bond of the layer `i` it is
at most `C₂₈M(a_i/a_n)ς`. The unit at the first end of the bond is at least `a_i/L`. -/
theorem IsSecondSource.exponent_le_sourceProfile (hS : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K ς J h h₀) (hK : 0 ≤ K) (hCς : 0 ≤ Cς) (hς₀ : 0 ≤ ς) (hς : ς ≤ Cς * ρ₀ n) (hρ : ∀ i, 0 ≤ ρ₀ i) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.layerBonds i hi) (hbY : b ∈ C.bondsWithin i hi (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y) :
    ‖J.exponent i b.1 b.2‖ ≤ h𝒳.sourceProfile hL ρ₀ c 0 (K * C.M * C.L * Cς) ((C.cells i hi).centre b.2) := by
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hM₁ : (1 : ℝ) ≤ C.M := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'
  have hKM : 0 ≤ K * C.M := mul_nonneg hK (zero_le_one.trans hM₁)
  have hT₀ : 0 ≤ h𝒳.sourceProfile hL ρ₀ c 0 (K * C.M * C.L * Cς) ((C.cells i hi).centre b.2) := h𝒳.sourceProfile_nonneg hL hρ le_rfl (mul_nonneg (mul_nonneg hKM hL₀.le) hCς) _
  by_cases h0 : b ∉ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D.layerBonds i hi ∨ b ∉ C.bondsMeeting i hi (ℓ.chainReducedRegion P.toOperationParams 𝒳)
  · rw [hS.exponent_eq_zero i hi b hb hbY h0, norm_zero]
    exact hT₀
  obtain ⟨hbD, hbZ⟩ : b ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D.layerBonds i hi ∧ b ∈ C.bondsMeeting i hi (ℓ.chainReducedRegion P.toOperationParams 𝒳) := by
    push_neg at h0
    exact h0
  have hin : i ≤ n := le_of_mem_layerBonds_outerSeqOn (h𝒳 := h𝒳) (hL := hL) (𝔟 := 𝔫.toBoundaryParams) (Y₀ := (C.pi n ℓ.ord_le).unionSites Y₂) hb
  obtain ⟨X, hX, hbX, -⟩ := h𝒳.exists_bondCells_subset_treatedBox hin hbZ
  obtain ⟨z, hz⟩ : ∃ z, z = (C.cells i hi).centre b.2 := ⟨_, rfl⟩
  have hzb : z ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := mem_treatedBoxRegion.2 ⟨X, hX, hz ▸ (Scales.mem_bondsWithin.1 hbX).1⟩
  have hzT : z ∈ ℓ.treatedRegion 𝒳 := h𝒳.treatedBoxRegion_subset_treatedRegion hzb
  have hsn : (h𝒳.chainNewSeq hL).spacingAt z = C.spacing n := congrArg C.spacing (h𝒳.sc_chainNewSeq_of_mem hL hzT)
  -- the unit at the first end
  have hso : C.spacing i ≤ C.L * (h𝒳.chainOldSeq hL).spacingAt z := by
    have h₁ : z ∈ (h𝒳.chainOldSeq hL).Ω (i - 1) := by
      refine (h𝒳.chainOldSeq hL).bondCells_subset_Ω_pred ?_ hi hbD (hz ▸ C.centre_mem_bondCells_left hi b)
      have h₂ : C.L ≤ C.L ^ C.eM := C.L_le_M
      omega
    have h₂ : i - 1 ≤ (h𝒳.chainOldSeq hL).toDomSeq.sc z := ((h𝒳.chainOldSeq hL).toDomSeq.mem_iff z _).1 ((DomainSeq.mem_toDomSeq_Ω (h𝒳.chainOldSeq hL)).2 h₁)
    have h₃ : C.spacing i ≤ C.spacing ((h𝒳.chainOldSeq hL).toDomSeq.sc z + 1) := C.spacing_monotone (by omega)
    rwa [C.spacing_succ] at h₃
  have hsn₀ := C.spacing_pos n
  have hsi : 0 ≤ C.spacing i / C.spacing n := (div_pos (C.spacing_pos i) hsn₀).le
  have hE : ‖J.exponent i b.1 b.2‖ ≤ K * C.M * (C.spacing i / C.spacing n) * (Cς * ρ₀ n) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hς (mul_nonneg hKM hsi))
    rcases hin.lt_or_eq with hlt | heq
    · exact (hS.exponent_le_of_lt i hi hlt b hb hbY).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK hM₁) hsi) hς₀)
    · subst heq
      rw [div_self hsn₀.ne', mul_one]
      exact hS.exponent_le b hb hbY
  have hb₁ : 1 ≤ ℓ.boxDecay P.toOperationParams 𝒳 c z := by
    have k := exp_le_boxDecay (ℓ := ℓ) (P := P.toOperationParams) (𝒳 := 𝒳) (c := c) (x := z) hzb
    rwa [Blocks.dinf_self, Nat.cast_zero, zero_div, mul_zero, neg_zero, Real.exp_zero] at k
  have hq : C.spacing i / C.spacing n ≤ C.L * ((h𝒳.chainOldSeq hL).spacingAt z / C.spacing n) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hso hsn₀.le
  have hq₀ : 0 ≤ (h𝒳.chainOldSeq hL).spacingAt z / C.spacing n := (div_pos ((h𝒳.chainOldSeq hL).spacingAt_pos z) hsn₀).le
  have hW : 0 ≤ K * C.M * C.L * Cς := mul_nonneg (mul_nonneg hKM hL₀.le) hCς
  rw [← hz, sourceProfile, h𝒳.layerProfile_of_mem hL hzT, hsn, zero_add]
  calc ‖J.exponent i b.1 b.2‖ ≤ K * C.M * (C.spacing i / C.spacing n) * (Cς * ρ₀ n) := hE
    _ ≤ K * C.M * (C.L * ((h𝒳.chainOldSeq hL).spacingAt z / C.spacing n)) * (Cς * ρ₀ n) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hKM) (mul_nonneg hCς (hρ n))
    _ = K * C.M * C.L * Cς * 1 * ((h𝒳.chainOldSeq hL).spacingAt z / C.spacing n) * ρ₀ n := by ring
    _ ≤ K * C.M * C.L * Cς * ℓ.boxDecay P.toOperationParams 𝒳 c z * ((h𝒳.chainOldSeq hL).spacingAt z / C.spacing n) * ρ₀ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb₁ hW) hq₀) (hρ n)

/-- **The source of the second link has the profile of the sources** (Core, the proof of `prop:chain-excess`, the source `S₂`; `eq:chain-sources`, `eq:link-bounds`). The number of the first part is a multiple of the constant `c_b` of the move and of
the boundary fields, which depends on `L`, `C_fl`, and `C_l` only. The number of the part which decays with the distance from the boxes is a multiple of `C_ς`. -/
theorem HasProfile.linkSource_le (hP : h𝒳.HasProfile hL 𝔫 ν.βd Y Y₂ Y₁ Z ρ₀ cb 𝔄 A J k₂ χ₂ 𝒜) (hJ : J.fluctuation = y₃) (hF : h𝒳.IsFirstConfig hL 𝔫 ν Y Z Wp Cfl Cl e₃ B 𝔄 A y₃ k₃) (hS : h𝒳.IsSecondSource hL 𝔫 ν Y₂ Z K ς J h h₀)
    {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
    (hE : let 𝔖 := h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)
      let U := ((SupportField.restrict 𝔖.X Z.base).extend 1).toConfig
      ∀ x ∈ 𝔖.Y, 𝔖.dataNorm ν.rate E x ≤ 2 * 𝔖.dataNorm ν.rate J.exponent x + Cl * 𝔖.unitNormOn (𝔖.boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₂)) ν.rate U J.outer x)
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆ (C.pi n ℓ.ord_le).unionSites Y) (hc : IsUnionOfComponents 𝒳 Y₂)
    (hCfl : 0 ≤ Cfl) (hCl : 0 ≤ Cl) (hcb : 0 ≤ cb) (hK : 0 ≤ K) (hCς : 0 ≤ Cς) (he : 0 ≤ e₃) (heς : e₃ ≤ Cς * ρ₀ n) (hς₀ : 0 ≤ ς) (hς : ς ≤ Cς * ρ₀ n) (hr : 0 < ν.rate) (hlog : 16 * Real.log C.L ≤ ν.rate * (27 * (C.L : ℝ) ^ C.eM))
    (hβ : ν.βd ∈ Set.Icc (0 : ℝ) 1) (hρ : ∀ i, 0 ≤ ρ₀ i)
    (hprof : ∀ (x y : Site C.size) (d : ℝ), (h𝒳.chainNewSeq hL).siteDist x y ≤ d → Real.exp (-(ν.rate / 8) * d) * h𝒳.layerProfile hL ρ₀ y ≤ 4 * h𝒳.layerProfile hL ρ₀ x)
    (hsm : ∀ y, ((1 + 8 * Cfl * (1 + Cl)) * cb + (K + 8 * Cfl * Real.exp (ν.rate / 4)) * Cς) * h𝒳.layerProfile hL ρ₀ y ≤ 1 / 5120) (x : Site C.size) :
    let 𝔖 := h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)
    let U := ((SupportField.restrict 𝔖.X Z.base).extend 1).toConfig
    𝔖.linkSource ν.rate ν.βd U 𝒜 E x ≤ h𝒳.sourceProfile hL ρ₀ (ν.rate / 8) (4 * (C.L : ℝ) ^ 2 * (2070 * ((1 + 8 * Cfl * (1 + Cl)) * cb) + 4 * (C.L : ℝ) ^ 2 * (Cl * cb)))
      (4 * (C.L : ℝ) ^ 2 * (2070 * ((K + 8 * Cfl * Real.exp (ν.rate / 4)) * Cς) + 8 * (C.L : ℝ) ^ 2 * (K * C.M * C.L * Cς))) x := by
  intro 𝔖 U
  have hL₀ : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hLn : 0 < C.L ^ n := pow_pos C.L_pos n
  have hW : 0 ≤ K * C.M * C.L * Cς := mul_nonneg (mul_nonneg (mul_nonneg hK (Nat.cast_nonneg _)) hL₀.le) hCς
  have hdist (x z : Site C.size) : (h𝒳.chainOldSeq hL).siteDist x z ≤ 𝔖.D'.siteDist x z :=
    DomainSeq.siteDist_le_of_Ω_subset (D := h𝒳.chainOldSeq hL) 𝔖.Ω_subset x z
  have hker {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 3 * ν.rate / 8 ≤ s) (x z : Site C.size) :
      Real.exp (-s * 𝔖.D'.siteDist x z) * h𝒳.sourceProfile hL ρ₀ (ν.rate / 8) a b z ≤ 4 * (C.L : ℝ) ^ 2 * h𝒳.sourceProfile hL ρ₀ (ν.rate / 8) a b x :=
    h𝒳.exp_mul_sourceProfile_le hL hr hlog hρ hprof ha hb (hdist x z) hs
  have hsp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : Site C.size) : 0 ≤ h𝒳.sourceProfile hL ρ₀ (ν.rate / 8) a b z := h𝒳.sourceProfile_nonneg hL hρ ha hb z
  have hL₂ : 0 ≤ 4 * (C.L : ℝ) ^ 2 := by positivity
  have hs₁ : 3 * ν.rate / 8 ≤ ν.rate := by linarith only [hr]
  have hs₂ : 3 * ν.rate / 8 ≤ ν.rate / 2 := by linarith only [hr]
  have ha₁ : 0 ≤ 2070 * ((1 + 8 * Cfl * (1 + Cl)) * cb) :=
    mul_nonneg (by norm_num) (mul_nonneg (add_nonneg zero_le_one (mul_nonneg (by linarith only [hCfl]) (by linarith only [hCl]))) hcb)
  have hb₁ : 0 ≤ 2070 * ((K + 8 * Cfl * Real.exp (ν.rate / 4)) * Cς) :=
    mul_nonneg (by norm_num) (mul_nonneg (add_nonneg hK (mul_nonneg (by linarith only [hCfl]) (Real.exp_pos _).le)) hCς)
  -- the field `𝒜`
  have h₁ : 𝔖.holderUnitNorm ν.rate ν.βd U 𝒜 x ≤ 4 * (C.L : ℝ) ^ 2 * h𝒳.sourceProfile hL ρ₀ (ν.rate / 8) (2070 * ((1 + 8 * Cfl * (1 + Cl)) * cb)) (2070 * ((K + 8 * Cfl * Real.exp (ν.rate / 4)) * Cς)) x := by
    refine Real.sSup_le (fun t ht ↦ ?_) (mul_nonneg hL₂ (hsp ha₁ hb₁ x))
    obtain ⟨y, hy, rfl⟩ := ht
    exact (mul_le_mul_of_nonneg_left (hP.unitNorm_add_unitHolder_le hJ hF hS hY₂ hc hCfl hCl hcb hK hCς he heς hς hr hβ hρ hprof hsm hy) (Real.exp_pos _).le).trans (hker ha₁ hb₁ hs₂ x y)
  -- the exponents of the boxes
  have h₂ (z : Site C.size) : 𝔖.dataNorm ν.rate J.exponent z ≤ 4 * (C.L : ℝ) ^ 2 * h𝒳.sourceProfile hL ρ₀ (ν.rate / 8) 0 (K * C.M * C.L * Cς) z :=
    (LocalisedSetting.dataNorm_le_iff (mul_nonneg hL₂ (hsp le_rfl hW z))).2 fun i hi b hb hbY ↦
      (mul_le_mul_of_nonneg_left (hS.exponent_le_sourceProfile (c := ν.rate / 8) hK hCς hς₀ hς hρ hb hbY) (Real.exp_pos _).le).trans (hker le_rfl hW hs₁ z _)
  -- the boundary field
  have h₃ (z : Site C.size) : 𝔖.unitNormOn (𝔖.boundarySites n ((C.pi n ℓ.ord_le).unionSites Y₂)) ν.rate U J.outer z ≤ 4 * (C.L : ℝ) ^ 2 * h𝒳.sourceProfile hL ρ₀ (ν.rate / 8) cb 0 z := by
    refine (LocalisedSetting.unitNormOn_le_iff (mul_nonneg hL₂ (hsp hcb le_rfl z))).2 fun y hy ↦ (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans (hker hcb le_rfl hs₁ z y)
    obtain ⟨hy₁, hy₂⟩ := mem_inter.1 hy
    obtain ⟨hyX, hyY⟩ := mem_inter.1 hy₁
    have hMc : C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n ≤ C.M * C.L ^ n :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right C.L_pos ((Nat.le_add_right _ 2).trans 𝔫.toBoundaryParams.eMc_add_two_le))
    have hMc₁ : 1 ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n := Nat.mul_pos (pow_pos C.L_pos _) hLn
    rw [mul_assoc] at hy₂
    have hbox : y ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := h𝒳.notMem_treatedBoxRegion_of_near hc (by omega) hyY hy₂
    obtain ⟨y', hy', hyy'⟩ := mem_siteNbhd.1 hyY
    obtain ⟨w, hw, hyw⟩ := mem_siteNbhd.1 hy₂
    have hbox' : y' ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := by
      refine h𝒳.notMem_treatedBoxRegion_of_near (m := 7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) hc (by omega) (mem_siteNbhd.2 ⟨y', hy', by rw [Blocks.dinf_self]; exact Nat.zero_le 1⟩) (mem_siteNbhd.2 ⟨w, hw, ?_⟩)
      have k := Blocks.dinf_triangle y' y w
      rw [Blocks.dinf_comm y' y] at k
      omega
    have hyp : y ∈ 𝔖.plusSites := by
      refine mem_inter.2 ⟨hyX, mem_siteNbhd.2 ⟨y', mem_sdiff.2 ⟨hy', fun h ↦ hbox' ?_⟩, hyy'⟩⟩
      exact h𝒳.chainReducedRegion_subset_treatedBoxRegion (h𝒳.chainNbhd_three_subset_chainReducedRegion (chainNbhd_mono (by norm_num) h))
    refine (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans ((hP.second_le y hyp (siteNbhd_mono Subset.rfl (by omega) hy₂)).trans (le_of_eq ?_))
    rw [sourceProfile, h𝒳.spacingAt_eq_of_notMem_treatedBoxRegion hL hbox, div_self ((h𝒳.chainNewSeq hL).spacingAt_pos y).ne', zero_mul, add_zero, mul_one]
  -- the function `E` of the link
  have ha₂ : 0 ≤ 4 * (C.L : ℝ) ^ 2 * (Cl * cb) := mul_nonneg hL₂ (mul_nonneg hCl hcb)
  have hb₂ : 0 ≤ 8 * (C.L : ℝ) ^ 2 * (K * C.M * C.L * Cς) := mul_nonneg (by positivity) hW
  have h₄ : 𝔖.dataNorm (ν.rate / 2) E x ≤ 4 * (C.L : ℝ) ^ 2 * h𝒳.sourceProfile hL ρ₀ (ν.rate / 8) (4 * (C.L : ℝ) ^ 2 * (Cl * cb)) (8 * (C.L : ℝ) ^ 2 * (K * C.M * C.L * Cς)) x := by
    refine (LocalisedSetting.dataNorm_le_iff (mul_nonneg hL₂ (hsp ha₂ hb₂ x))).2 fun i hi b hb hbY ↦ (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le).trans (hker ha₂ hb₂ hs₂ x _)
    obtain ⟨z, hz⟩ : ∃ z, z = (C.cells i hi).centre b.2 := ⟨_, rfl⟩
    have hzY : z ∈ 𝔖.Y := hz ▸ (Scales.mem_bondsWithin.1 hbY).1
    have k₁ := (LocalisedSetting.dataNorm_le_iff (𝔖 := 𝔖) (δ := ν.rate) (E := E) (x := z) LocalisedSetting.dataNorm_nonneg).1 le_rfl i hi b hb hbY
    rw [← hz, 𝔖.D'.siteDist_self, mul_zero, Real.exp_zero, one_mul] at k₁
    rw [← hz]
    refine k₁.trans ((hE z hzY).trans ((add_le_add (mul_le_mul_of_nonneg_left (h₂ z) zero_le_two) (mul_le_mul_of_nonneg_left (h₃ z) hCl)).trans (le_of_eq ?_)))
    rw [sourceProfile, sourceProfile, sourceProfile]
    ring
  refine (add_le_add h₁ h₄).trans (le_of_eq ?_)
  rw [sourceProfile, sourceProfile, sourceProfile]
  ring

end CoreLean.WilsonLoop.Label.AreSmallOld

end
