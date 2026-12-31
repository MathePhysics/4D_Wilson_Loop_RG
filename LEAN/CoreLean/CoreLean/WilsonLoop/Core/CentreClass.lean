module

public import CoreLean.WilsonLoop.Core.CentreContinuation
public import CoreLean.WilsonLoop.Core.CentreCurrent
public import CoreLean.WilsonLoop.Core.DensityMargin
public import CoreLean.WilsonLoop.Core.ThirdCentreRegular

/-!
# The continued real centre in the layers of the label

Core `lem:third-gauge-regular`, `prop:membership-chain`. The critical
sequence is localised. The regularity required of the gauge field of a
reading is on the original domains.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages PairConcrete RetainedSmallField
  RetainedVariational LatticePaths LatticeKappa SupportField WalkFamilies Transports

variable {C : CubeSystem} {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {n R : ℕ} [NeZero R] {ρ : StepRadii} {ℓ : Label C n}
  {X Y I O : Finset (Site C.size)} {α τ : ℕ → ℝ}
  {U : Config N C.size} {H : Form1 N C.size}
  {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- Numbers for the continuation. The index `m i x` is the layer of
the argument used for the plaquette and the current starting at `x`. -/
structure CentreClassNumbers (ℓ : Label C n) (I : Finset (Site C.size))
    (N : ℕ) (ρ : StepRadii) (B ε a c K : ℝ) (α τ : ℕ → ℝ)
    (m : ℕ → Site C.size → ℕ) (E : ℕ → Site C.size → ℝ) : Prop where
  /-- Small data for the minimiser. -/
  data : 0 ≤ B ∧ 0 ≤ ε ∧ ε ≤ a
  /-- The regularity radii in the layer comparison. -/
  growth : RadiusGrowth ρ.reg
  /-- The envelope for the critical current in the localised domains. -/
  envelope : Monotone α ∧ 0 ≤ α 0 ∧ ∀ i ≤ n, α i ≤ c ∧ α i ≤ ρ.factor .large n i * ρ.reg i
  /-- The inner plaquettes, allowing one boundary layer. -/
  inner : ∀ i ≤ n, ∀ x ∈ I ∩ ℓ.Ω i, (C.L : ℝ) ^ 3 * (B * ε) ≤ α i
  /-- Reserve half the current bound for the commutator. -/
  current : 2 * K ≤ ρ.Kreg
  /-- The six plaquettes of a bond at scale zero. -/
  zero : 6 * N ≤ ρ.Kreg
  /-- Regularity on the enlarged support. -/
  support : ∀ i ≤ n, ρ.Kreg * ρ.reg i ≤ τ i
  /-- Smallness for the plaquette and the current remainder, including
  plaquettes based one step before the bond. -/
  small : ∀ i ≤ n, let t := (C.L : ℝ) ^ 2 * (ρ.factor .strict n (i - 1) * ρ.reg (i - 1))
    Real.sqrt N * t ≤ 1 / 512 ∧ t ≤ 1 / (48 * Real.sqrt N)
  /-- Smallness for moving a plaquette in the layer of the argument. -/
  plaq : ∀ i ≤ n, Real.sqrt N * (ρ.factor .strict n i * ρ.reg i) ≤ 1 / 512
  /-- The comparison form pays for the change of plaquettes of the
  critical sequence and for the current of the cut-off field. -/
  excess : ∀ i ≤ n, ∀ x ∈ ℓ.Ω i, x ∉ I →
    3 * E i x ≤ 1 / 512 ∧ 3 * E i x ≤ 1 / (48 * Real.sqrt N) ∧
    C.spacing i / C.spacing (m i x) * (ρ.factor .strict n (m i x) * ρ.reg (m i x)) +
      10 * E i x ≤ α i ∧
    2 * ((60 + 2048 * N) * E i x) ≤ min (ρ.β * ρ.θ / 2) ((1 - ρ.θ) * (1 - ρ.β)) *
      (if i = m i x then 2⁻¹ ^ (n - i) else 1) * ρ.reg i

private theorem centreClassScale {i m : ℕ} {a r : ℝ} (him : i ≤ m) (hr : 0 ≤ r)
    (h : a ≤ r * (C.spacing 0 / C.spacing m) ^ 2) :
    a ≤ C.spacing i / C.spacing m * r * (C.spacing 0 / C.spacing i) ^ 2 := by
  have hm : 0 < C.spacing m := C.spacing_pos _
  have hi : 0 < C.spacing i := C.spacing_pos _
  refine h.trans ?_
  calc
    _ = (C.spacing i / C.spacing m) ^ 2 * r * (C.spacing 0 / C.spacing i) ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one (by positivity) ((div_le_one hm).2 (C.spacing_monotone him))
        (by decide : 2 ≠ 0)) hr) (sq_nonneg _)

private theorem centreClassTransport (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R)
    {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {J : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    (hΩ : ∀ i, Ω i = C.toScales.toTorus (ℓ.Ω i))
    (hJ : J = C.toScales.toTorus (X ∩ ℓ.support))
    (hv : ρ.IsValid N D₀.toSeqDom.L) (hK : 6 * N ≤ ρ.Kreg)
    (hτ : ∀ i ≤ n, ρ.Kreg * ρ.reg i ≤ τ i)
    (hU : IsGField G U)
    (hp : ∀ i ≤ n, 1 ≤ i → ∀ x ∈ ℓ.Ω i,
      centreRegularAt hG C.toScales U x i (ρ.factor .large n i * ρ.reg i) ρ.Kreg)
    (hz : ∀ μ ν x, μ ≠ ν → plaqCorners x μ ν ⊆ ℓ.supportPlus →
      CoreLean.hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        ρ.factor .large n 0 * ρ.reg 0) :
    IsLayerRegular hG D₀.toSeqDom ρ.Kreg (fun i ↦ ρ.factor .large n i * ρ.reg i)
      (selfRoot hG D₀.toSeqDom n Ω J (U.cast D₀.size_eq_N0)).P ∧
    IsRegularIn hG D₀.toSeqDom τ n Ω
      (latSupport D₀.toSeqDom (Site.cast D₀.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size))))
      (U.cast D₀.size_eq_N0) := by
  let b := fun i ↦ ρ.factor .large n i * ρ.reg i
  let Z := latSupport D₀.toSeqDom (Site.cast D₀.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size)))
  have hb (i) (hi : i ≤ n) : 0 ≤ b i := mul_nonneg
    ((show (0 : ℝ) ≤ 1 / 16 by norm_num).trans
      (hv.factor_mem (S := D₀.toSeqDom) .large hi).1) (hv.reg_nonneg i)
  have hZ : RetainedSmallField.fineSet D₀.toSeqDom Z =
      Site.cast D₀.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size)) :=
    Set.ext fun _ ↦ ef_mem_latSupport
  have hsub : RetainedSmallField.fineSet D₀.toSeqDom J ⊆ RetainedSmallField.fineSet D₀.toSeqDom Z := by
    rw [hJ, hZ, ← D₀.ef_preimage_toTorus]
    exact Set.preimage_mono (C.toScales.toTorus_mono (inter_subset_right.trans ℓ.support_subset_supportPlus))
  have h0 (μ x) (h : (μ,x) ∈ innerBondsIn ℓ.supportPlus) :
      C.spacing 0 ^ 3 * ‖current (C.spacing 0 : ℂ) hG U μ x‖ ≤ ρ.Kreg * b 0 := by
    have hu : U.IsGaugeField := fun i y ↦ G.unitary _ (hU i y)
    have hh : ‖current (C.spacing 0 : ℂ) hG U μ x‖ ≤
        6 * N * b 0 / ‖(C.spacing 0 : ℂ)‖ ^ 3 :=
      SupportCont.opNorm_current_le (C.spacing 0 : ℂ) hG U μ x (ε := b 0)
        (fun ν _ ↦ G.unitary _ (hU ν _))
        (fun ν _ ↦ ⟨plaq_mem_unitary hu ν μ x, plaq_mem_unitary hu ν μ _⟩)
        (fun ν hn ↦ ⟨hz ν μ _ hn (mem_innerBondsIn.1 h ν hn).1,
          hz ν μ _ hn (mem_innerBondsIn.1 h ν hn).2⟩)
    rw [Complex.norm_real, Real.norm_of_nonneg (C.spacing_pos _).le] at hh
    exact ((le_div_iff₀' (pow_pos (C.spacing_pos _) 3)).1 hh).trans
      (mul_le_mul_of_nonneg_right hK (hb _ (Nat.zero_le n)))
  have hall (T : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT)))
      (hT : RetainedSmallField.fineSet D₀.toSeqDom T ⊆ RetainedSmallField.fineSet D₀.toSeqDom Z) :
      IsLayerRegular hG D₀.toSeqDom ρ.Kreg b
        (selfRoot hG D₀.toSeqDom n Ω T (U.cast D₀.size_eq_N0)).P := by
    have hmem (i) (x : Site C.size) (hx : D₀.toSeqDom.ef (x.cast D₀.size_eq_N0) ∈ Ω i) :
        x ∈ ℓ.Ω i := D₀.ef_cast_mem_toTorus_iff.1 ((hΩ i) ▸ hx)
    refine ⟨hv.one_le_Kreg, (isGField_cast D₀.size_eq_N0).2 hU, ?_, ?_, ?_, ?_⟩
    · intro i hi hi1 μ ν x hx
      obtain ⟨y,rfl⟩ : ∃ y : Site C.size, y.cast D₀.size_eq_N0 = x :=
        Site.cast_surjective D₀.size_eq_N0 x
      change CoreLean.hs ((plaq (U.cast D₀.size_eq_N0) μ ν (y.cast D₀.size_eq_N0) :
        Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _
      rw [plaq_cast, D₀.a0_toSeqDom, D₀.sp_toSeqDom]
      by_cases hn : μ = ν
      · subst ν
        rw [plaq_self, Units.val_one, sub_self, SupportCont.hs_zero]
        exact mul_nonneg (hb i hi) (sq_nonneg _)
      exact (hp i hi hi1 y (hmem i y hx.1)).1 μ ν hn
    · intro i hi hi1 μ x hx
      obtain ⟨y,rfl⟩ : ∃ y : Site C.size, y.cast D₀.size_eq_N0 = x :=
        Site.cast_surjective D₀.size_eq_N0 x
      change ‖current (aC D₀.toSeqDom) hG (U.cast D₀.size_eq_N0) μ (y.cast D₀.size_eq_N0)‖ ≤ _
      rw [D₀.aC_toSeqDom, current_cast, D₀.sp_toSeqDom]
      exact (le_div_iff₀' (pow_pos (C.spacing_pos _) 3)).2 ((hp i hi hi1 y (hmem i y hx.1)).2 μ)
    · intro i hi μ ν x hn hx h
      obtain ⟨y,rfl⟩ : ∃ y : Site C.size, y.cast D₀.size_eq_N0 = x :=
        Site.cast_surjective D₀.size_eq_N0 x
      change CoreLean.hs ((plaq (U.cast D₀.size_eq_N0) μ ν (y.cast D₀.size_eq_N0) :
        Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _
      rw [plaq_cast, D₀.a0_toSeqDom, D₀.sp_toSeqDom]
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · rw [div_self (C.spacing_pos _).ne', one_pow, mul_one]
        exact hz μ ν y hn ((plaqIn_fineSet_cast_iff hZ).1 (h.mono hT))
      exact (hp i hi hi1 y (hmem i y hx)).1 μ ν hn
    · intro i hi μ x hx h
      obtain ⟨y,rfl⟩ : ∃ y : Site C.size, y.cast D₀.size_eq_N0 = x :=
        Site.cast_surjective D₀.size_eq_N0 x
      change _ * ‖current (aC D₀.toSeqDom) hG (U.cast D₀.size_eq_N0) μ (y.cast D₀.size_eq_N0)‖ ≤ _
      rw [D₀.aC_toSeqDom, current_cast, D₀.sp_toSeqDom]
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · exact h0 μ y ((isInteriorBond_fineSet_cast_iff hZ).1
          (WalkFamilies.isInteriorBond_mono (S := D₀.toSeqDom) hT h))
      exact (hp i hi hi1 y (hmem i y hx)).2 μ
  refine ⟨hall J hsub, (hall Z Set.Subset.rfl).regularIn (τ := τ) hb fun i hi ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hv.reg_nonneg i)
    (hv.factor_mem (S := D₀.toSeqDom) .large hi).2) (zero_le_one.trans hv.one_le_Kreg)).trans (hτ i hi)

/-- The two regularity assertions for reading the old terms, with
the centre on the reading bonds and the argument outside the enlargement.
The constants are those of `centreLabelCurrent`. -/
theorem exists_centreClass [CompactSpace G.carrier] (hG : G.LieInput)
    (hc : IsClosed G.mats) (hc' : G.carrier ≤ G.complexified)
    (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R) (hL : 28 ≤ C.L) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {n : ℕ} (ℓ : Label C n) (𝔟 : BoundaryParams C G)
      {X Y I O : Finset (Site C.size)} (grid : CubeGrid C.size),
      grid.side = C.L ^ (C.eM - 1) * C.L ^ n → grid.enlargeSites 1 X ⊆ Y →
      I ⊆ X → O ⊆ Y →
      let D := ℓ.labelSeqOn 𝔟 Y
      let T := Y ∩ ℓ.supportPlus
      ∀ {r : ℝ} {hr : G.IsLogRadius r} {a₀ a₁ B ε : ℝ} {Kd : BackgroundFieldNumbers}
        {V : Data G C.toScales} {Z : MinimiserCentre G C.toScales},
      D.MinimiserHyp hr T hG a₀ a₁ B → D.IsCentreAt hr hG T a₀ a₁ Kd ε V Z →
      IsRegularData hr D T V ε →
      ∀ {ρ : StepRadii} {α τ : ℕ → ℝ} {m : ℕ → Site C.size → ℕ}
        {E : ℕ → Site C.size → ℝ}, ρ.IsValid N D₀.toSeqDom.L →
      CentreClassNumbers ℓ I N ρ B ε a₁ c K α τ m E →
      ∀ {Ω Δ : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
        {A J : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))},
      (∀ i, Ω i = C.toScales.toTorus (ℓ.Ω i)) → J = C.toScales.toTorus (X ∩ ℓ.support) →
      ∀ {U : Config N C.size} {H : Form1 N C.size}
        {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      IsLayerRegular hG D₀.toSeqDom ρ.Kreg (fun i ↦ ρ.θ * layerFactor ρ.β n i * ρ.reg i)
        (selfRoot hG D₀.toSeqDom n Δ A (U.cast D₀.size_eq_N0)).P →
      (∀ i ≤ n, ∀ x ∈ ℓ.Ω i ∩ ℓ.supportPlus, x ∉ I →
        i ≤ m i x ∧ m i x ≤ n ∧ D₀.toSeqDom.ef (x.cast D₀.size_eq_N0) ∈ Δ (m i x) ∧
        ∀ y ∈ siteNbhd {x} 2 ∩ ℓ.supportPlus, D₀.toSeqDom.ef (y.cast D₀.size_eq_N0) ∈ A ∧
          D₀.toSeqDom.ef (y.cast D₀.size_eq_N0) ∈ Δ (i - 1)) →
      (∀ x ∈ T, x ∉ I → siteNbhd {x} 1 ∩ T ⊆ O) →
      (∀ x, g x ∈ G.carrier) → (∀ b ∈ bondsIn O, H b.1 b.2 ∈ G.lie) →
      EqOnBondsIn O (Z.field.toConfig.gauge g⁻¹) (expMul (C.spacing 0 : ℂ) H U) →
      (∀ i ≤ n, ∀ x ∈ ℓ.Ω i ∩ T, x ∉ I → ∀ y ∈ siteNbhd {x} 1 ∩ O,
        unitNorm U H (C.spacing i) y ≤ E i x) →
      ∃ χ g' H', let W := centreContinuation C.toScales U Z.field.toConfig χ g' H'
        IsUnitCutoff C.toScales n 2 χ ∧ EqOnBondsIn X W Z.field.toConfig ∧
        EqOnBondsIn Yᶜ W U ∧
        IsLayerRegular hG D₀.toSeqDom ρ.Kreg (fun i ↦ ρ.factor .large n i * ρ.reg i)
          (selfRoot hG D₀.toSeqDom n Ω J (W.cast D₀.size_eq_N0)).P ∧
        IsRegularIn hG D₀.toSeqDom τ n Ω
          (latSupport D₀.toSeqDom (Site.cast D₀.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size))))
          (W.cast D₀.size_eq_N0) := by
  classical
  have hL' : 28 ≤ D₀.toSeqDom.L := hL
  let P := centreLabelCurrent hG hc C.L C.three_le_L
  let c := Classical.choose P
  let K := Classical.choose (Classical.choose_spec P)
  have hcK : 0 < c ∧ 1 ≤ K :=
    ⟨(Classical.choose_spec (Classical.choose_spec P)).1,
      (Classical.choose_spec (Classical.choose_spec P)).2.1⟩
  refine ⟨c, K, hcK.1, hcK.2, ?_⟩
  intro n ℓ 𝔟 X Y I O grid hside hen hIX hOY D T r hr a₀ a₁ B ε Kd V Z hmin hcen hdata
    ρ α τ m E hv hn Ω Δ A J hΩ hJ U H g hu hgeom houter hg hl he hH
  have hv' : ρ.IsValid N D₀.toSeqDom.L := hv
  let S := C.toScales
  let V₁ := Z.field.toConfig
  let f := fun i ↦ ρ.factor .strict n i * ρ.reg i
  let b := fun i ↦ ρ.factor .large n i * ρ.reg i
  let N₁ := fun x : Site C.size ↦ siteNbhd {x} 1
  let N₂ := fun x : Site C.size ↦ siteNbhd {x} 2
  let L := siteNbhd X (2 + 4 * C.L ^ n)
  have hU : IsGField G U := (isGField_cast D₀.size_eq_N0).1 hu.real
  have hdepth : siteNbhd X (1 + 5 * C.L ^ n) ⊆ Y ∧ ∀ i ≤ n, ∀ x ∈ L,
      DistGE (minimalDepth S 𝔟.eMc 𝔟.M₁ i) Yᶜ {x} := centreLabelDepth (X := X) (Y := Y) (n := n) 𝔟 hL grid hside hen
  obtain ⟨χ, hχ, hone, hzone, hbuf⟩ : ∃ χ, IsUnitCutoff S n 2 χ ∧
      (∀ y ∈ siteNbhd X 1, χ y = 1) ∧
      (∀ x, x ∈ L ∨ ∀ y ∈ N₁ x, χ y = 0) ∧
      ∀ y, χ y ≠ 0 → siteNbhd {y} (C.L ^ n) ⊆ Y :=
    centreCutoff S n X Y hdepth.1
  have hLsub (x) (hx : x ∈ L) : N₁ x ⊆ Y := by
    have hp : 1 ≤ C.L ^ n := Nat.one_le_pow _ _ C.L_pos
    have heM : 𝔟.eMc + 2 ≤ C.eM := 𝔟.eMc_add_two_le
    have hs : 28 * C.L ^ n ≤ grid.side := by
      rw [hside]
      exact Nat.mul_le_mul_right _ (hL.trans
        ((pow_one C.L).symm.le.trans (Nat.pow_le_pow_right C.L_pos (by omega))))
    have hf : siteNbhd X grid.side ⊆ Y := by
      simpa only [mul_one] using (grid.siteNbhd_subset_enlargeSites 1 X).trans hen
    exact (siteNbhd_mono (singleton_subset_iff.2 hx) le_rfl).trans
      ((siteNbhd_siteNbhd_subset X _ 1).trans ((siteNbhd_mono (Subset.refl X)
        (show 2 + 4 * C.L ^ n + 1 ≤ grid.side by omega)).trans hf))
  have self (x) : x ∈ N₁ x := subset_siteNbhd _ _ (mem_singleton_self _)
  have hXD : X ⊆ L := subset_siteNbhd _ _
  have hsub (i) (hi : i ≤ n) (x) (hx : x ∈ ℓ.Ω i) (hxL : x ∈ L) : x ∈ D.Ω i :=
    mem_inter.2 ⟨hx, subset_minimalSeq_Ω_of_distGE (S := S) (heMc := 𝔟.heMc)
      (hn := ℓ.ord_le) (X := Y) hi (hdepth.2 i hi x hxL) (mem_singleton_self x)⟩
  have hn12 (x) : N₁ x ⊆ N₂ x := siteNbhd_mono (Subset.refl _) (by decide)
  have hn2 (i) (hi : i ≤ n) (hi1 : 1 ≤ i) (x) (hx : x ∈ ℓ.Ω i) : N₂ x ⊆ ℓ.supportPlus := by
    have hxW : x ∈ ℓ.support := ℓ.Ω_one_subset_support (hi1.trans hi)
      (ℓ.toDomainSeq.Ω_anti hi1 hx)
    intro y hy
    have hd : dinf y x ≤ 2 := by simpa only [N₂, mem_siteNbhd, mem_singleton, exists_eq_left] using hy
    exact ℓ.mem_supportPlus_of_mem_support hxW
      (hd.trans ((show 2 ≤ C.L by omega).trans (Nat.le_mul_of_pos_left _
        (pow_pos C.L_pos C.eM))))
  have hα (i) (hi : i ≤ n) : 0 ≤ α i ∧ α i ≤ b i :=
    ⟨hn.envelope.2.1.trans (hn.envelope.1 (Nat.zero_le i)), (hn.envelope.2.2 i hi).2⟩
  have hf (i) (hi : i ≤ n) : 0 ≤ f i :=
    mul_nonneg ((show (0 : ℝ) ≤ 1 / 16 by norm_num).trans
      (hv'.factor_mem (S := D₀.toSeqDom) .strict hi).1) (hv'.reg_nonneg i)
  have hpl (i) (hi : i ≤ n) (x : Site C.size) (hx : D₀.toSeqDom.ef (x.cast D₀.size_eq_N0) ∈ Δ i)
      (μ ν) (hne : μ ≠ ν)
      (hp : ∀ y ∈ plaqCorners x μ ν, D₀.toSeqDom.ef (y.cast D₀.size_eq_N0) ∈ A) :
      CoreLean.hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        f i * (C.spacing 0 / C.spacing i) ^ 2 := by
    have hpc : PlaqIn (RetainedSmallField.fineSet D₀.toSeqDom A) μ ν (x.cast D₀.size_eq_N0) := by
      refine PlaqIn.mono ((plaqIn_image_cast D₀.size_eq_N0 (μ := μ) (ν := ν) (x := x)
        (A := (plaqCorners x μ ν : Set (Site C.size)))).2 (plaqIn_coe_iff.2 (Subset.refl _))) ?_
      rintro _ ⟨y, hy, rfl⟩
      exact hp y hy
    have hp' : CoreLean.hs ((plaq (U.cast D₀.size_eq_N0) μ ν (x.cast D₀.size_eq_N0) :
        Matrix (Fin N) (Fin N) ℂ) - 1) ≤ f i * (a0 D₀.toSeqDom /
          sp D₀.toSeqDom.L D₀.toSeqDom.k i) ^ 2 := hu.plaqIn i hi μ ν _ hne hx hpc
    rwa [plaq_cast, D₀.a0_toSeqDom, D₀.sp_toSeqDom] at hp'
  have hpx (i) (hi : i ≤ n) (x) (hx : x ∈ ℓ.Ω i) (hxW : x ∈ ℓ.supportPlus)
      (hout : x ∉ I) (μ ν) (hne : μ ≠ ν) (hp : plaqCorners x μ ν ⊆ ℓ.supportPlus) :
      CoreLean.hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        C.spacing i / C.spacing (m i x) * f (m i x) * (C.spacing 0 / C.spacing i) ^ 2 := by
    have h : i ≤ m i x ∧ m i x ≤ n ∧ D₀.toSeqDom.ef (x.cast D₀.size_eq_N0) ∈ Δ (m i x) ∧
        ∀ y ∈ N₂ x ∩ ℓ.supportPlus, D₀.toSeqDom.ef (y.cast D₀.size_eq_N0) ∈ A ∧
          D₀.toSeqDom.ef (y.cast D₀.size_eq_N0) ∈ Δ (i - 1) :=
      hgeom i hi x (mem_inter.2 ⟨hx,hxW⟩) hout
    have hcorn : plaqCorners x μ ν ⊆ N₁ x :=
      plaqCorners_subset_siteNbhd hne (mem_singleton_self x) (mem_plaqCorners_self _ _ _)
    exact centreClassScale (C := C) h.1 (hf _ h.2.1)
      (hpl _ h.2.1 x h.2.2.1 μ ν hne fun y hy ↦
        (h.2.2.2 y (mem_inter.2 ⟨hn12 x (hcorn hy), hp hy⟩)).1)
  have hB : 0 ≤ B * ε := mul_nonneg hn.data.1 hn.data.2.1
  have hL₁ : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
  have hreg : restrict T Z.field ∈ regularFields D T hG (B * ε) := by
    rw [hcen.restrict_field]
    exact hmin.toMinimiserUniquenessHyp.axialMinimiser_mem_regularFields _
      hn.data.2.1 hn.data.2.2 hdata
  have hRM : 4 * C.L ≤ 27 * C.L ^ 𝔟.eMc := hmin.four_mul_L_le
  have hinner : IsRegularIn hG D₀.toSeqDom (fun _ ↦ (C.L : ℝ) ^ 3 * (B * ε)) n
      (fun i ↦ C.toTorus (D.Ω i)) (C.toTorus T) (V₁.cast D₀.size_eq_N0) :=
    thirdCentreRegularIn (D := D) (X := T) (Ω := D.Ω) (j := n) (U := Z.field)
      (τ := fun _ ↦ (C.L : ℝ) ^ 3 * (B * ε)) D₀ hB (by omega) hreg
      ℓ.ord_le (Subset.refl _) (fun _ _ ↦ inter_subset_right) (fun _ _ ↦ le_rfl)
  have hVpl (i) (hi : i ≤ n) (x) (hx : x ∈ ℓ.Ω i) (hxT : x ∈ T)
      (μ ν) (hp : plaqCorners x μ ν ⊆ T) :
      CoreLean.hs ((plaq V₁ μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        α i * (C.spacing 0 / C.spacing i) ^ 2 := by
    by_cases hne : μ = ν
    · subst ν
      rw [plaq_self, Units.val_one, sub_self, SupportCont.hs_zero]
      exact mul_nonneg (hα i hi).1 (sq_nonneg _)
    by_cases hin : x ∈ I
    · rw [← D₀.a0_toSeqDom, ← D₀.sp_toSeqDom, ← plaq_cast D₀.size_eq_N0]
      exact (hinner.plaq i hi μ ν _ hne (D₀.ef_cast_mem_toTorus_iff.2
        (hsub i hi x hx (hXD (hIX hin)))) ((plaqIn_fineSet_cast_iff
          (D₀.ef_preimage_toTorus T)).2 hp)).trans
        (mul_le_mul_of_nonneg_right (hn.inner i hi x (mem_inter.2 ⟨hin,hx⟩)) (sq_nonneg _))
    have hco : plaqCorners x μ ν ⊆ O := (subset_inter
      (plaqCorners_subset_siteNbhd hne (mem_singleton_self x) (mem_plaqCorners_self _ _ _))
      hp).trans (houter x hxT hin)
    have hm : i ≤ m i x ∧ m i x ≤ n := by
      let h := hgeom i hi x (mem_inter.2 ⟨hx,(mem_inter.1 hxT).2⟩) hin
      exact ⟨h.1,h.2.1⟩
    have hq : C.spacing i / C.spacing (m i x) ≤ 1 :=
      (div_le_one (C.spacing_pos _)).2 (C.spacing_monotone hm.1)
    have hs : Real.sqrt N * (C.spacing i / C.spacing (m i x) * f (m i x)) ≤ 1 / 512 :=
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hf _ hm.2) hq)
        (Real.sqrt_nonneg _)).trans (hn.plaq _ hm.2)
    have hE : E i x ≤ 1 / 512 := by linarith only [(hn.excess i hi x hx hin).1]
    rw [← hs_plaq_gauge_sub_one (x := x) (u := g⁻¹) (G.carrier.inv_mem (hg x))]
    unfold V₁
    rw [plaq_congr_of_bondsIn he hco]
    exact (hs_plaq_expMul_sub_one_le (S := S) (A := H) hU
      (C.spacing_monotone (Nat.zero_le i))
      (mul_nonneg (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le) (hf _ hm.2))
      hs hE (hpx i hi x hx (mem_inter.1 hxT).2 hin μ ν hne (hp.trans inter_subset_right))
      (hH i hi x (mem_inter.2 ⟨hx,hxT⟩) hin x (mem_inter.2
        ⟨self x,hco (mem_plaqCorners_self _ _ _)⟩))).trans
      (mul_le_mul_of_nonneg_right (hn.excess i hi x hx hin).2.2.1 (sq_nonneg _))
  have hcrit : IsLayerCritical hG D.toSeqDom α n (Site.cast D.size_eq_N0 '' (T : Set (Site C.size)))
      (V₁.cast D.size_eq_N0) := by
    refine centreLayerCritical (D := D) (T := T) (I := I) (m := n) (α := α) (U₁ := Z.field)
      hmin hcen.restrict_field hdata hn.data.2.1 hn.data.2.2 hn.data.1 ℓ.ord_le ?_ ?_
    · intro i hi x hx
      exact (le_mul_of_one_le_left hB (one_le_pow₀ hL₁)).trans
        (hn.inner i hi x (mem_inter.2 ⟨(mem_inter.1 hx).1,(mem_inter.1 (mem_inter.1 hx).2).1⟩))
    · intro i hi μ ν x _ hp
      have hx : x ∈ T ∩ D.Ω i := hp (mem_plaqCorners_self _ _ _)
      exact hVpl i hi x (mem_inter.1 (mem_inter.1 hx).2).1 (mem_inter.1 hx).1
        μ ν (hp.trans inter_subset_left)
  have hV (i) (hi : i ≤ n) (x) (hx : x ∈ ℓ.Ω i) (hxL : x ∈ L) (hxT : N₁ x ⊆ T) :
      centreRegularAt hG S V₁ x i (α i) K := by
    refine ⟨fun μ ν hne ↦ hVpl i hi x hx (hxT (self x)) μ ν
      ((plaqCorners_subset_siteNbhd hne (mem_singleton_self x)
        (mem_plaqCorners_self _ _ _)).trans hxT), fun μ ↦ ?_⟩
    exact (Classical.choose_spec (Classical.choose_spec P)).2.2 ℓ 𝔟 Y T rfl hRM
      (α := α) (U := V₁) hcrit hn.envelope.1 hn.envelope.2.1 i hi (hn.envelope.2.2 i hi).1
      μ x hx (hdepth.2 i hi x hxL)
      (innerBondsIn_mono hxT (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ))
  let g' := fun x ↦ if x ∈ Y then g x else 1
  have hg' (x) : g' x ∈ G.carrier := by
    unfold g'
    split
    · exact hg x
    · exact G.carrier.one_mem
  have he' : EqOnBondsIn O (V₁.gauge g'⁻¹) (expMul (C.spacing 0 : ℂ) H U) := by
    intro d hd
    rw [← he d hd]
    simp only [Config.gauge, Pi.inv_apply, g', ite_eq_left (hOY (mem_bondsIn.1 hd).1),
      ite_eq_left (hOY (mem_bondsIn.1 hd).2), V₁]
  let W := centreContinuation S U V₁ χ g' H
  let R₁ := fun i ↦ if 1 ≤ i then ℓ.Ω i else ∅
  have hpos : ∀ i ≤ n, ∀ x ∈ R₁ i, centreRegularAt hG S W x i (b i) ρ.Kreg := by
    refine centreLayerBound (S := S) (U := U) (V := V₁) (H := H) (g := g') (χ := χ)
      hG hc' D₀ hL (θ := ρ.θ) (b := ρ.β) (K := ρ.Kreg) (C := K)
      (by linarith only [hv'.half_le]) hv'.lt_one.le hv'.β_nonneg hv'.β_le
      hv'.one_le_Kreg hn.current (n := n) (Ω := R₁) (r := ρ.reg) (α := α)
      hv'.reg_nonneg hn.growth hU hg' hχ hα ?_
    intro i hi x hx
    have hi1 : 1 ≤ i := by
      by_contra h
      simp only [R₁, ite_eq_right h, notMem_empty] at hx
    rw [show R₁ i = ℓ.Ω i from ite_eq_left hi1] at hx
    have hw : N₂ x ⊆ ℓ.supportPlus := hn2 i hi hi1 x hx
    have hW : N₁ x ⊆ ℓ.supportPlus := (hn12 x).trans hw
    by_cases hin : x ∈ I
    · have hxL : x ∈ L := hXD (hIX hin)
      exact .inl ⟨fun y hy ↦ hone y (siteNbhd_mono (singleton_subset_iff.2 (hIX hin))
        le_rfl hy), hV i hi x hx hxL (subset_inter (hLsub x hxL) hW)⟩
    let q := hgeom i hi x (mem_inter.2 ⟨hx,hW (self x)⟩) hin
    have hA (y) (hy : y ∈ N₂ x) : D₀.toSeqDom.ef (Site.cast D₀.size_eq_N0 y) ∈ A :=
      (q.2.2.2 y (mem_inter.2 ⟨hy,hw hy⟩)).1
    refine .inr ⟨m i x, q.1, ⟨fun μ ν hne ↦ hpl _ q.2.1 x q.2.2.1 μ ν hne
      fun y hy ↦ hA y (hn12 x (plaqCorners_subset_siteNbhd hne (mem_singleton_self x)
        (mem_plaqCorners_self _ _ _) hy)), ?_⟩, ?_⟩
    · intro μ
      have hb : IsInteriorBond D₀.toSeqDom (RetainedSmallField.fineSet D₀.toSeqDom A)
          μ (x.cast D₀.size_eq_N0) := by
        refine WalkFamilies.isInteriorBond_mono (W := RetainedSmallField.fineSet D₀.toSeqDom
          (C.toTorus (N₁ x))) ?_ ((isInteriorBond_fineSet_cast_iff
          (D₀.ef_preimage_toTorus (N₁ x))).2 (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ))
        change D₀.toSeqDom.ef ⁻¹' C.toTorus (N₁ x) ⊆ _
        rw [D₀.ef_preimage_toTorus]
        rintro _ ⟨y,hy,rfl⟩
        exact hA y (hn12 x hy)
      have hcur : sp D₀.toSeqDom.L D₀.toSeqDom.k (m i x) ^ 3 *
          ‖current (aC D₀.toSeqDom) hG (U.cast D₀.size_eq_N0) μ (x.cast D₀.size_eq_N0)‖ ≤
            ρ.Kreg * f (m i x) := hu.currentIn _ q.2.1 μ _ q.2.2.1 hb
      rw [D₀.sp_toSeqDom, D₀.aC_toSeqDom, current_cast] at hcur
      exact hcur
    rcases hzone x with hxL | hz
    · have hT : N₁ x ⊆ T := subset_inter (hLsub x hxL) hW
      have hxT : x ∈ T := hT (self x)
      have hO : N₁ x ⊆ O := (subset_inter (Subset.refl _) hT).trans (houter x hxT hin)
      let t := (C.L : ℝ) ^ 2 * f (i - 1)
      have hi' : i - 1 ≤ n := (Nat.sub_le _ _).trans hi
      let hexc := hn.excess i hi x hx hin
      refine .inr ⟨hV i hi x hx hxL hT, he'.mono hO,
        fun d hd ↦ hl d (bondsIn_mono hO hd), E i x, t,
        fun y hy ↦ hH i hi x (mem_inter.2 ⟨hx,hxT⟩) hin y (mem_inter.2 ⟨hy,hO hy⟩),
        ?_, mul_nonneg (sq_nonneg _) (hf _ hi'), (hn.small i hi).1, (hn.small i hi).2,
        hexc.1, hexc.2.1, hexc.2.2.2⟩
      intro y hy μ ν hne
      have hcorn : plaqCorners y μ ν ⊆ N₂ x :=
        (plaqCorners_subset_siteNbhd hne hy (mem_plaqCorners_self _ _ _)).trans
          (siteNbhd_siteNbhd_subset {x} 1 1)
      refine (hpl _ hi' y (q.2.2.2 y (mem_inter.2 ⟨hn12 x hy,hW hy⟩)).2 μ ν hne
        fun z hz ↦ hA z (hcorn hz)).trans_eq ?_
      have heqi : C.spacing i = C.L * C.spacing (i - 1) := by
        rw [← C.spacing_succ, Nat.sub_add_cancel hi1]
      have hsp : 0 < C.spacing (i - 1) := C.spacing_pos _
      have hLpos : 0 < (C.L : ℝ) := by positivity
      change _ = ((C.L : ℝ) ^ 2 * f (i - 1)) * (C.spacing 0 / C.spacing i) ^ 2
      rw [heqi]
      field_simp
    · exact .inl hz
  let H' : Form1 N C.size := fun μ x ↦ if H μ x ∈ G.lie then H μ x else 0
  let W' := centreContinuation S U V₁ χ g' H'
  have hreal (μ x) : H' μ x ∈ G.lie := by
    unfold H'
    split
    · assumption
    · exact G.zero_mem_lie
  let read := centreRead (S := S) (H := H') (X := X) (χ := χ) hG hU
    Z.field.isGField_toConfig hg' (fun y _ _ μ ↦ hreal μ y) hone
  have hW' : IsGField G W' := read.1
  have hW : EqOnBondsIn ℓ.supportPlus W' W := by
    intro d hd
    by_cases h1 : χ d.2 = 1
    · simp only [W', W, centreContinuation, h1, ite_true]
    by_cases h0 : χ d.2 = 0
    · simp only [W', W, centreContinuation, Config.gauge, expMul, scaleForm_apply,
        h0, Complex.ofReal_zero, zero_smul]
    have hY : N₁ d.2 ⊆ Y := (siteNbhd_mono (Subset.refl _)
      (Nat.one_le_pow _ _ C.L_pos)).trans (hbuf d.2 h0)
    have hxT : d.2 ∈ T := mem_inter.2 ⟨hY (self _),(mem_bondsIn.1 hd).1⟩
    have hout : d.2 ∉ I := fun h ↦ h1 (hone _ (subset_siteNbhd _ _ (hIX h)))
    have hy : d.2 + unit _ d.1 ∈ N₁ d.2 :=
      mem_siteNbhd.2 ⟨_,mem_singleton_self _,dinf_add_unit _ _⟩
    have hdO : d ∈ bondsIn O := mem_bondsIn.2
      ⟨houter _ hxT hout (mem_inter.2 ⟨self _,hxT⟩),
       houter _ hxT hout (mem_inter.2 ⟨hy,mem_inter.2 ⟨hY hy,(mem_bondsIn.1 hd).2⟩⟩)⟩
    simp only [W', W, centreContinuation, Config.gauge, expMul, scaleForm_apply, H',
      ite_eq_left (hl d hdO)]
  have hzero (μ ν : Fin 4) (x) (hne : μ ≠ ν) (hp : plaqCorners x μ ν ⊆ ℓ.supportPlus) :
      CoreLean.hs ((plaq W' μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ b 0 := by
    have h0 : x ∈ ℓ.Ω 0 := ℓ.Ω_zero.symm ▸ mem_univ x
    have hw : x ∈ ℓ.supportPlus := hp (mem_plaqCorners_self _ _ _)
    have hpc : plaqCorners x μ ν ⊆ N₁ x :=
      plaqCorners_subset_siteNbhd hne (mem_singleton_self x) (mem_plaqCorners_self _ _ _)
    have hr0 : (C.spacing 0 / C.spacing 0) ^ 2 = 1 := by
      rw [div_self (C.spacing_pos _).ne', one_pow]
    by_cases hin : x ∈ I
    · have hxL : x ∈ L := hXD (hIX hin)
      have ht : plaqCorners x μ ν ⊆ T := subset_inter (hpc.trans (hLsub x hxL)) hp
      rw [(read.2.2 x (hIX hin) μ).1 ν]
      exact (hVpl 0 (Nat.zero_le _) x h0 (ht (mem_plaqCorners_self _ _ _)) μ ν ht).trans
        (by rw [hr0,mul_one]; exact (hα 0 (Nat.zero_le _)).2)
    rw [plaq_congr_of_bondsIn hW hp]
    let q := hgeom 0 (Nat.zero_le _) x (mem_inter.2 ⟨h0,hw⟩) hin
    let a := C.spacing 0 / C.spacing (m 0 x) * f (m 0 x)
    have ha : 0 ≤ a := mul_nonneg (div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le)
      (hf _ q.2.1)
    have hpU : CoreLean.hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        a * (C.spacing 0 / C.spacing 0) ^ 2 := hpx 0 (Nat.zero_le _) x h0 hw hin μ ν hne hp
    have hpay (u : ℝ)
        (hu₀ : u ≤ min (ρ.β * ρ.θ / 2) ((1 - ρ.θ) * (1 - ρ.β)) *
          (if 0 = m 0 x then 2⁻¹ ^ (n - 0) else 1) * ρ.reg 0) : a + u ≤ b 0 := by
      have hle : sp D₀.toSeqDom.L D₀.toSeqDom.k 0 /
          sp D₀.toSeqDom.L D₀.toSeqDom.k (m 0 x) * f (m 0 x) + u ≤
          (if n < n then ρ.θ * layerFactor ρ.β n 0 else layerFactorPlus ρ.θ ρ.β n 0) * ρ.reg 0 :=
        layerFactor_mul_add_le (S := D₀.toSeqDom) (n := n) (j := n) (i := 0)
          (m := m 0 x) (r := ρ.reg) (t := u) hL' (θ := ρ.θ) (β := ρ.β)
          (by linarith only [hv'.half_le]) hv'.lt_one.le hv'.β_nonneg hv'.β_le
          (Nat.zero_le _) le_rfl q.1 hv'.reg_nonneg hn.growth
          (fun eq ↦ by rw [ite_eq_left eq] at hu₀; rwa [← eq])
          (fun lt ↦ by rwa [ite_eq_right lt.ne, mul_one] at hu₀)
      rw [D₀.sp_toSeqDom, D₀.sp_toSeqDom, ite_eq_right (lt_irrefl n)] at hle
      exact hle
    rcases hzone x with hxL | hz
    · have ht : plaqCorners x μ ν ⊆ T := subset_inter (hpc.trans (hLsub x hxL)) hp
      have hxT : x ∈ T := ht (mem_plaqCorners_self _ _ _)
      have hco : plaqCorners x μ ν ⊆ O := (subset_inter hpc ht).trans (houter x hxT hin)
      have hE : unitNorm U H (C.spacing 0) x ≤ E 0 x :=
        hH 0 (Nat.zero_le _) x (mem_inter.2 ⟨h0,hxT⟩) hin x
          (mem_inter.2 ⟨self x,hco (mem_plaqCorners_self _ _ _)⟩)
      have hE₀ : 0 ≤ E 0 x := (unitNorm_nonneg (C.spacing_pos _).le).trans hE
      have hs : Real.sqrt N * a ≤ 1 / 512 :=
        (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hf _ q.2.1)
          ((div_le_one (C.spacing_pos _)).2 (C.spacing_monotone q.1)))
          (Real.sqrt_nonneg _)).trans (hn.plaq _ q.2.1)
      let M := (expMul (C.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) H) U).gauge g'
      have heM : EqOnBondsIn O W M := by
        intro d hd
        by_cases hy : χ d.2 = 1
        · have eq : expMul (C.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) H) U d.1 d.2 =
              V₁.gauge g'⁻¹ d.1 d.2 := by
            rw [he' d hd]
            simp only [expMul, scaleForm_apply, hy, Complex.ofReal_one, one_smul]
          change (if χ d.2 = 1 then V₁ d.1 d.2 else M d.1 d.2) = M d.1 d.2
          rw [ite_eq_left hy]
          unfold M
          rw [Config.gauge, eq, Config.gauge]
          simp [S, mul_assoc]
        exact ite_eq_right hy
      rw [plaq_congr_of_bondsIn heM hco]
      let hexc := hn.excess 0 (Nat.zero_le _) x h0 hin
      refine (centrePlaquette (S := S) (g := g') (a := C.spacing 0) (H := H) hU
        (hg' x) hχ le_rfl (C.spacing_monotone (Nat.zero_le n)) hE hpU ha hs hexc.1).trans ?_
      change _ + 30 * E 0 x * (C.spacing 0 / C.spacing 0) ^ 2 ≤ b 0
      rw [hr0, mul_one] at hpU ⊢
      exact (add_le_add hpU le_rfl).trans (hpay _ ((mul_le_mul_of_nonneg_right
        (by linarith only [Nat.cast_nonneg (α := ℝ) N] :
          (30 : ℝ) ≤ 2 * (60 + 2048 * N)) hE₀).trans (by rw [mul_assoc]; exact hexc.2.2.2)))
    · have he0 : EqOnBondsIn (N₁ x) W (U.gauge g') := by
        intro d hd
        simp only [W, centreContinuation, hz d.2 (mem_bondsIn.1 hd).1, zero_ne_one,
          ite_false, Config.gauge, expMul, scaleForm_apply, Complex.ofReal_zero,
          zero_smul, smul_zero, expU_zero, one_mul]
        rfl
      rw [plaq_congr_of_bondsIn he0 hpc, hs_plaq_gauge_sub_one (hg' x)]
      rw [hr0,mul_one] at hpU
      refine hpU.trans ((add_zero a).symm.le.trans (hpay 0 ?_))
      exact mul_nonneg (mul_nonneg (le_min (by
        have ht : 0 ≤ ρ.θ := by linarith only [hv'.half_le]
        exact div_nonneg (mul_nonneg hv'.β_nonneg ht) (by norm_num))
        (mul_nonneg (sub_nonneg.2 hv'.lt_one.le) (by linarith only [hv'.β_le])))
        (by split <;> positivity)) (hv'.reg_nonneg _)
  refine ⟨χ,g',H',hχ,read.2.1,centreExterior (S := S) (U := U) (V := V₁)
    (H := H') (χ := χ) (g := g') (Y := Y) (fun y hy ↦ ite_eq_right hy)
    (fun y hy ↦ Classical.byContradiction fun h ↦ hy (hbuf y h (subset_siteNbhd _ _ (mem_singleton_self _)))),
    centreClassTransport (ℓ := ℓ) (ρ := ρ) (X := X) (τ := τ) (U := W') (hG := hG)
      D₀ hΩ hJ hv' hn.zero hn.support hW' ?_ hzero⟩
  intro i hi h1 x hx
  have h : centreRegularAt hG S W x i (b i) ρ.Kreg :=
    hpos i hi x (by simpa only [R₁,ite_eq_left h1] using hx)
  have heq : EqOnBondsIn (N₁ x) W' W := hW.mono ((hn12 x).trans (hn2 i hi h1 x hx))
  constructor
  · intro μ ν hne
    rw [plaq_congr_of_bondsIn heq (plaqCorners_subset_siteNbhd hne
      (mem_singleton_self x) (mem_plaqCorners_self _ _ _))]
    exact h.1 μ ν hne
  · intro μ
    rw [current_congr_of_eqOnBondsIn _ hG heq (b := (μ,x))
      (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self x) μ)]
    exact h.2 μ

omit [NeZero N] [NeZero R] in
/-- The estimate from `thirdCentreComparison` in a reading unit.
At a neighbouring site across the layer boundary the quadratic
change of unit applies to the derivative term. -/
theorem centreClassSize {e : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
    {p : Site C.size → ℝ} {E : ℕ → Site C.size → ℝ} {T : Finset (Site C.size)}
    (hH : ∀ x ∈ O, unitNorm U H (D.spacingAt x) x ≤ p x)
    (hs : ∀ i ≤ n, ∀ x ∈ ℓ.Ω i ∩ T, x ∉ I → ∀ y ∈ siteNbhd {x} 1 ∩ O,
      let a := C.spacing i / D.spacingAt y
      max a (a ^ 2) * p y ≤ E i x) :
    ∀ i ≤ n, ∀ x ∈ ℓ.Ω i ∩ T, x ∉ I → ∀ y ∈ siteNbhd {x} 1 ∩ O,
      unitNorm U H (C.spacing i) y ≤ E i x := by
  intro i hi x hx hout y hy
  let a := C.spacing i / D.spacingAt y
  have hc : 0 < D.spacingAt y := D.spacingAt_pos y
  have ha : C.spacing i = a * D.spacingAt y := (div_mul_cancel₀ _ hc.ne').symm
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hH y (mem_inter.1 hy).2)
    (show 0 ≤ max a (a ^ 2) from (sq_nonneg _).trans (le_max_right _ _))).trans
      (hs i hi x hx hout y hy))
  unfold unitNorm
  rw [ha,mul_pow,mul_add, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (mul_nonneg hc.le (norm_nonneg _))) (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (mul_nonneg (sq_nonneg _) (norm_nonneg _)))

/-- Inner regularity for the zero form in `prop:membership-chain`(c).
Only layers meeting the inner chart use the data bound. -/
theorem centreClassInner [CompactSpace G.carrier]
    (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R)
    {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {J : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    (hΩ : ∀ i, Ω i = C.toScales.toTorus (ℓ.Ω i)) (hJ : J = C.toScales.toTorus I)
    {𝔟 : BoundaryParams C G} {r : ℝ} {hr : G.IsLogRadius r}
    {a₀ a₁ B ε : ℝ} {Kd : BackgroundFieldNumbers} {Z : MinimiserCentre G C.toScales}
    {T : Finset (Site C.size)}
    (hmin : (ℓ.labelSeqOn 𝔟 Y).MinimiserHyp hr T hG a₀ a₁ B)
    (hcen : (ℓ.labelSeqOn 𝔟 Y).IsCentreAt hr hG T a₀ a₁ Kd ε Z.data Z)
    (hdata : IsRegularData hr (ℓ.labelSeqOn 𝔟 Y) T Z.data ε)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hε' : ε ≤ a₁)
    (hI : I ⊆ T) (hi : I ⊆ siteNbhd X (2 + 4 * C.L ^ n))
    (hd : ∀ i ≤ n, ∀ x ∈ siteNbhd X (2 + 4 * C.L ^ n),
      DistGE (minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ i) Yᶜ {x})
    (hs : ∀ i ≤ n, ∀ x ∈ I ∩ ℓ.Ω i, (C.L : ℝ) ^ 3 * (B * ε) ≤ ρ.reg i / 16) :
    IsRegularIn hG D₀.toSeqDom (fun i ↦ ρ.reg i / 16) n Ω J
      (Z.field.toConfig.cast D₀.size_eq_N0) := by
  let D := ℓ.labelSeqOn 𝔟 Y
  have hreg : restrict T Z.field ∈ regularFields D T hG (B * ε) := by
    rw [hcen.restrict_field]
    exact hmin.toMinimiserUniquenessHyp.axialMinimiser_mem_regularFields _ hε hε' hdata
  have hRM : 4 * C.L ≤ 27 * C.L ^ 𝔟.eMc := hmin.four_mul_L_le
  have hL : 3 ≤ C.L := C.three_le_L
  have hsub (i) (h : i ≤ n) : I ∩ ℓ.Ω i ⊆ D.Ω i := by
    intro x hx
    exact mem_inter.2 ⟨(mem_inter.1 hx).2,subset_minimalSeq_Ω_of_distGE (S := C.toScales)
      (heMc := 𝔟.heMc) (hn := ℓ.ord_le) (X := Y) h (hd i h x (hi (mem_inter.1 hx).1))
      (mem_singleton_self x)⟩
  let H := thirdCentreRegularIn (D := D) (X := I) (Ω := ℓ.Ω) (j := n) (U := Z.field)
    (τ := fun _ ↦ (C.L : ℝ) ^ 3 * (B * ε)) D₀ (mul_nonneg hB hε) (by omega) hreg
    ℓ.ord_le hI hsub (fun _ _ ↦ le_rfl)
  rw [hJ,funext hΩ]
  have num (i) (hil : i ≤ n) (x : Site (SequenceAverages.N0 D₀.toSeqDom))
      (hx : D₀.toSeqDom.ef x ∈ C.toTorus (ℓ.Ω i)) (hx' : D₀.toSeqDom.ef x ∈ C.toTorus I) :
      (C.L : ℝ) ^ 3 * (B * ε) ≤ ρ.reg i / 16 := by
    obtain ⟨y,rfl⟩ : ∃ y : Site C.size, y.cast D₀.size_eq_N0 = x :=
      Site.cast_surjective D₀.size_eq_N0 x
    exact hs i hil y (mem_inter.2
      ⟨D₀.ef_cast_mem_toTorus_iff.1 hx',D₀.ef_cast_mem_toTorus_iff.1 hx⟩)
  exact ⟨fun i hil μ ν x hne hx hp ↦ (H.plaq i hil μ ν x hne hx hp).trans
    (mul_le_mul_of_nonneg_right (num i hil x hx hp.1) (sq_nonneg _)),
    fun i hil μ x hx hb ↦ (H.current i hil μ x hx hb).trans (num i hil x hx hb.1.1)⟩

end CoreLean.WilsonLoop
