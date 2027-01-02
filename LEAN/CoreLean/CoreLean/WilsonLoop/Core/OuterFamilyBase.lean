module

public import CoreLean.WilsonLoop.Core.BaseStepMinimiser
public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge

/-!
# The outer family as minimisers over the argument gauge field

Core, `def:chain-base`, `lem:frame-base` and `prop:chain-membership`(iii).
The radii here bound the values and the sources. The Hölder constant
of the argument does not enter the distance.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label AverageHolo RetainedVariational SequenceIndex SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- The largest of the argument radii up to the order of the label. -/
def outerArgumentRadius (θ b : ℝ) (n : ℕ) (ρ₁ : ℕ → ℝ) : ℝ :=
  max 0 <| (Finset.range (n + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
    (fun i ↦ θ * layerFactor b n i * ρ₁ i)

/-- A common radius for the cells, the sources and the comparison rows
(`lem:frame-base`). Here `s` bounds the data moves, the rows, the flow
sources and the endpoint factors before composition. -/
def outerBaseRadius (L : ℕ) (q s Cfl cg Kg : ℝ) : ℝ :=
  max (max (L * q) s) (2 * (s + max (2 * (L * (Cfl * s) + L * q)) (2 * (cg * s) + Kg * q)))

open Lattices SeqDom SequenceAverages PairConcrete

omit [NeZero N] [CompactSpace G.carrier] in
/-- The argument chart in `def:chain-pair`. The cells of the bond can
meet the preceding layer, which costs one factor of `L`. -/
theorem ExplicitConditions.outerArgumentChart {C : CubeSystem} {hD₀ : C.eM ≤ C.mT}
    {R₀ : ℕ} [NeZero R₀] (D₀ : DomainSeq C.toScales C.eM hD₀ R₀)
    {n i : ℕ} {hi : i ≤ C.k} {d : Fin 4 × Site (C.cellNum i)}
    {βd θ b CJ : ℝ} {ρ₀ ρ₁ : ℕ → ℝ}
    {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {Y : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {U Ub W : Config N C.size} {V : GField G C.size} {F : Form1 N C.size}
    {J p : Form1 N (SequenceAverages.N0 D₀.toSeqDom)}
    {K₀ : Form2 N (SequenceAverages.N0 D₀.toSeqDom)} {ψ : Form0 N (SequenceAverages.N0 D₀.toSeqDom)}
    (hG : G.LieInput)
    (h : ExplicitConditions D₀.toSeqDom G βd Ω n Y (fun m ↦ θ * layerFactor b n m)
      ρ₀ ρ₁ CJ (Ub.cast D₀.size_eq_N0) J (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 F) K₀ ψ p)
    (hw : EqOnBondsIn (C.bondCells hi d) W Ub)
    (hu : EqOnBondsIn (C.bondCells hi d) V.toConfig U)
    (hcell : ∀ a ∈ bondsIn (C.bondCells hi d),
      (a.2.cast D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet D₀.toSeqDom Y) a.1 ∧
      ∃ m, InLayer D₀.toSeqDom Ω n m (a.2.cast D₀.size_eq_N0) ∧ i ≤ m + 1) ∨ Ub a.1 a.2 = U a.1 a.2) :
    IsBaseStepChart (S := C.toScales) hi d V (fun _ ↦ 1) W
      (C.L * outerArgumentRadius θ b n ρ₁) := by
  have hq : 0 ≤ outerArgumentRadius θ b n ρ₁ := le_max_left _ _
  -- the form is zero on the bonds on which the argument is the gauge field
  classical
  obtain ⟨F₀, hF₀⟩ : ∃ F₀ : Form1 N C.size, ∀ μ x, F₀ μ x = if Ub μ x = U μ x then 0 else F μ x := ⟨_, fun _ _ ↦ rfl⟩
  refine IsBaseStepChart.of_form (S := C.toScales) (hi := hi) (b := d) (U := V)
    (F := F₀) (W := W) hG ?_ (by positivity) ?_
  · intro a ha
    by_cases hau : Ub a.1 a.2 = U a.1 a.2
    · rw [hw a ha, expMul, hu a ha, hF₀, ite_eq_left hau, hau, smul_zero, expU_zero, one_mul]
    have hcell' := (hcell a ha).resolve_right hau
    have he : Ub.cast D₀.size_eq_N0 a.1 (a.2.cast D₀.size_eq_N0) =
        expU ((Complex.I * aC D₀.toSeqDom) • Form1.cast D₀.size_eq_N0 F a.1 (a.2.cast D₀.size_eq_N0)) *
          U.cast D₀.size_eq_N0 a.1 (a.2.cast D₀.size_eq_N0) := h.rep _ _ hcell'.1
    rw [Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast, D₀.aC_toSeqDom] at he
    rw [hw a ha, expMul, hu a ha, hF₀, ite_eq_right hau]
    exact he
  intro a ha
  by_cases hau : Ub a.1 a.2 = U a.1 a.2
  · rw [hF₀, ite_eq_left hau, norm_zero, mul_zero]
    exact ⟨(G.lieCSubmodule hG).zero_mem, mul_nonneg (Nat.cast_nonneg _) hq⟩
  rw [hF₀, ite_eq_right hau]
  rcases (hcell a ha).resolve_right hau with ⟨hb, m, hm, him⟩
  have hf : Form1.cast D₀.size_eq_N0 F a.1 (a.2.cast D₀.size_eq_N0) ∈ G.lieC :=
    h.form_mem _ _ hb
  rw [Form1.cast_apply_cast] at hf
  have hs : sp D₀.toSeqDom.L D₀.toSeqDom.k m *
      ‖Form1.cast D₀.size_eq_N0 F a.1 (a.2.cast D₀.size_eq_N0)‖ ≤ θ * layerFactor b n m * ρ₁ m :=
    h.form_sup m _ hm _ hb
  rw [D₀.sp_toSeqDom, Form1.cast_apply_cast] at hs
  have ht : θ * layerFactor b n m * ρ₁ m ≤ outerArgumentRadius θ b n ρ₁ :=
    ((Finset.range (n + 1)).le_sup' (fun l ↦ θ * layerFactor b n l * ρ₁ l)
      (Finset.mem_range.2 (Nat.lt_succ_iff.2 hm.le))).trans (le_max_right _ _)
  refine ⟨hf, (mul_le_mul_of_nonneg_right (C.spacing_monotone him) (norm_nonneg _)).trans ?_⟩
  rw [C.spacing_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs.trans ht) (Nat.cast_nonneg _)

/-- The base clause at every parameter of the outer family
(`prop:chain-membership`(iii)). -/
theorem HasSupportMovedMinimiser.exists_outerBase
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A B ϱ : ℝ, 0 < c ∧ 1 ≤ A ∧ 1 ≤ B ∧
    ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
    ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : OperationParams⦄
        ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P 𝒳)
        ⦃Y₁ Y₂ Y₃ : Finset (Site C'.size)⦄,
      (∃ hg, (C'.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion Y₁) →
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃Z₀ : MinimiserCentre G C'.toScales⦄ ⦃V₀ : Data G C'.toScales⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c →
      IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁) (Y₁ ∩ ℓ.linkSupport)
        (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data ε →
      (ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (Y₁ ∩ ℓ.linkSupport)
        𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε
        (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z).data
        (ℓ.thirdLink P 𝒳 𝔫.toBoundaryParams Y₁ Z) →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁)
        (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) V₀ ε →
      (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))
        𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε V₀ Z₀ →
      ∀ ⦃A' : ℂ → ℓ.ChainArguments N⦄ ⦃h : Site C'.size → G.carrier⦄ ⦃α θ b s Cfl cg Kg η : ℝ⦄
        ⦃ρ₁ : ℕ → ℝ⦄,
      let q₀ := outerArgumentRadius θ b n ρ₁
      let t := outerBaseRadius L q₀ s Cfl cg Kg
      0 ≤ s → 0 ≤ Cfl → η ≤ s →
      0 ≤ α → α ≤ c → t ≤ c →
      A * (136 + 1539 * B) * t ≤ ε →
    let D := ℓ.labelSeqOn 𝔫.toBoundaryParams Y₁
    let D' := h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁
    let T := Y₁ ∩ ℓ.linkSupport
    let T' := Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)
    ℓ.toDomainSeq.OuterAveragesAgree D 𝔫.cubeTest.hr T Z.field₂ →
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C'.k), ∀ b ∈ D.layerBonds i hi ∩ C'.bondsWithin i hi T,
      C'.PlaqLeOnBlocks hi b Z.base α ∧
      (b ∉ ℓ.toDomainSeq.layerBonds i hi →
        ∃ u : Site C'.size → G.carrier,
          IsBaseStepChart (S := C'.toScales) hi b Z.base u Z.field₂.toConfig t ∧
          IsBaseStepChart (S := C'.toScales) hi b Z.base u (ℓ.toDomainSeq.gaugedMove (A' (y * Complex.I)).form₁
            (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₂ Y₃ Z (A' (y * Complex.I)))) t) ∧
      (b ∈ ℓ.toDomainSeq.layerBonds i hi →
        b ∉ C'.bondsMeeting i hi (ℓ.chainNbhd P (ℓ.componentsIn 𝒳 Y₁) 1) →
        (∀ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∈ C'.bondsWithin i hi (ℓ.componentInterior X) →
          G.IsMoveOn {b} ((Z.labelData X).toComplex i) s ((A' (y * Complex.I)).labelData X i)) ∧
        ((∀ X ∈ ℓ.componentsIn 𝒳 Y₁, b ∉ C'.bondsWithin i hi (ℓ.componentInterior X)) →
          IsBaseStepChart (S := C'.toScales) hi b Z.base (fun _ ↦ 1) (A' (y * Complex.I)).config (C'.L * q₀)))) →
    (∀ i (hi : i ≤ C'.k), ∀ b ∈ D'.layerBonds i hi ∩ C'.bondsWithin i hi T',
      C'.PlaqLeOnBlocks hi b Z.base α ∧
        ∃ u : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          IsBaseStepChart (S := C'.toScales) hi b Z.base (D'.cellGauge h) (Z.field₂.toConfig.gauge u) t ∧
          ∃ Y ∈ G.lieC, ‖Y‖ ≤ s ∧ C'.complexAverages Z.field₁.toConfig i b.1 b.2 =
            expU (Complex.I • Y) * (C'.complexAverages Z.field₂.toConfig i).gauge
              (fun y ↦ u ((C'.cells i hi).centre y)) b.1 b.2) →
    (∀ i (hi : i ≤ C'.k), ∀ b ∈ D'.layerBonds i hi ∩ C'.bondsWithin i hi T',
      V₀ i b.1 b.2 = Data.averages 𝔫.cubeTest.hr Z.base i b.1 b.2) →
      ∀ ⦃Λ : ℕ → Finset (Site C'.size)⦄ ⦃X : Finset (Site C'.size)⦄
        ⦃U : Config N C'.size⦄ ⦃W : ℂ → Config N C'.size⦄ ⦃u q : Site C'.size → G.carrier⦄
        ⦃w k₂ : ℂ → Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄,
      (∀ l ≤ n, Λ l ⊆ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).Ω l) →
      X ⊆ Y₁ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) →
      EqOnBondsIn X U (Z₀.field.toConfig.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, EqOnBondsIn X (h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport Y₁ Y₂ Y₃ Z (A' (y * Complex.I))) ((W (y * Complex.I)).gauge (w (y * Complex.I)))) →
      (∀ x ∈ X, q x * u x = h (bc (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL Y₁).toDomSeq x)) →
      ∀ ⦃κ : Site C'.size → ℝ⦄,
      (∀ x ∈ X, κ x ≤ s) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ X, ∃ p ∈ G.complexified, ‖(p : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        2 * κ x + 128 * η ∧ w (y * Complex.I) x = p * k₂ (y * Complex.I) x) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ X, ∃ e ∈ G.complexified, ∃ g ∈ G.complexified,
        ‖(e : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ s ∧
        ‖(g : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (cg * s) + Kg * q₀ ∧
        k₂ (y * Complex.I) x = e * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ) * g⁻¹) →
      ∀ ⦃ϱ' : ℝ⦄, ϱ' ≤ 27 * (C'.L : ℝ) ^ eMc →
        ∀ y ∈ Set.Icc (-1 : ℝ) 1, K.IsMinimiserBase hr hG Kd C'.toScales ϱ' ε (A * (136 + 1539 * B) * t) n Λ X U (W (y * Complex.I)) := by
  rcases hS.exists_isMinimiserBase_of_values hK with ⟨c, A, B, ϱ, hc, hA, hB, H⟩
  refine ⟨c, A, B, ϱ, hc, hA, hB, ?_⟩
  intro eMc hMc hϱ C' hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 Y₁ Y₂ Y₃ hY₁ Z Z₀ V₀ ε hε hεc
    hV₁ hZ₁ hV₀ hZ₀ A' h α θ b s Cfl cg Kg η ρ₁ q₀ t hs hC hη hα hαc htc he
    D D' T T' hreal hlabel hcommon hav Λ X U W u q w k₂ hΛ hX hU hW hq κ hκ hp hg ϱ' hϱ' y hy
  have hq₀ : 0 ≤ q₀ := le_max_left _ _
  have hqt : C'.L * q₀ ≤ t := by
    rw [h𝔫.L_eq]
    exact (le_max_left _ s).trans (le_max_left _ _)
  have hst : s ≤ t := (le_max_right (L * q₀) _).trans (le_max_left _ _)
  have ht : 0 ≤ t := hs.trans hst
  have hη' : η ≤ 3 * B * t := (hη.trans hst).trans
    (le_mul_of_one_le_left ht (by linarith only [hB]))
  have hk : 2 * (cg * s) + Kg * q₀ ≤ t := by
    let m := max (2 * (L * (Cfl * s) + L * q₀)) (2 * (cg * s) + Kg * q₀)
    have hm : 0 ≤ m := le_trans (by positivity) (le_max_left _ _)
    exact (le_max_right _ _).trans (le_trans
      (show m ≤ 2 * (s + m) by linarith only [hs, hm]) (le_max_right _ _))
  refine H (eMc := eMc) (C' := C') (𝔫 := 𝔫) (n := n) (ℓ := ℓ) (P := P) (𝒳 := 𝒳)
    (Y₁ := Y₁) (Y₂ := Y₂) (Y₃ := Y₃) (Z := Z) (Z₀ := Z₀) (V₀ := V₀) (ε := ε)
    (A' := A' (y * Complex.I)) (h := h) (α := α) (t := t) (j := n) (Λ := Λ)
    (X := X) (U := U) (W := W (y * Complex.I)) (u := u) (q := q)
    (w := w (y * Complex.I)) (k₂ := k₂ (y * Complex.I)) (κ := κ) (ϱ' := ϱ')
    hMc hϱ hL h𝔫 h𝒳 hY₁ hε hεc hV₁ hZ₁ hV₀ hZ₀ hα hαc ht htc he hreal ?_ ?_ hav
    hΛ hX hU (hW y hy) hq (fun x hx ↦ (hκ x hx).trans hst) ?_ ?_ hϱ'
  · intro i hi d hd
    rcases hlabel y hy i hi d hd with ⟨hr, ho, hi'⟩
    refine ⟨hr, ho, fun hd' hn ↦ ?_⟩
    rcases hi' hd' hn with ⟨hm, ha⟩
    refine ⟨fun X hX hdX ↦ (hm X hX hdX).mono subset_rfl hst, fun hn' ↦ ?_⟩
    rcases ha hn' with ⟨F, k, heq, hv, he'⟩
    refine ⟨F, k, heq, fun a ha ↦ ⟨(hv a ha).1, (hv a ha).2.trans hqt⟩, fun x hx ↦ ?_⟩
    rcases he' x hx with ⟨l, hl, hs', he''⟩
    exact ⟨l, hl, hs'.trans hqt, he''⟩
  · intro i hi d hd
    rcases hcommon i hi d hd with ⟨hr, u, hu, Y, hY, hYn, eq⟩
    exact ⟨hr, u, hu, Y, hY, hYn.trans hst, eq⟩
  · intro x hx
    rcases hp y hy x hx with ⟨p, hpc, hpn, ew⟩
    exact ⟨p, hpc, hpn.trans (by gcongr), ew⟩
  · intro x hx
    rcases hg y hy x hx with ⟨e, hec, g, hgc, hen, hgn, ek⟩
    exact ⟨e, hec, g, hgc, hen.trans hst, hgn.trans hk, ek⟩

end CoreLean.WilsonLoop

end
