module

public import CoreLean.WilsonLoop.Core.StepExponentLink
public import CoreLean.WilsonLoop.Core.RPartLink

@[expose] public section

/-!
# The second family and the terms of the operation as parts of the exponent at a step

Core (`BALABAN_CORE.tex`), the proof of `prop:inner-exponent`, the hypotheses (b) and (c), for the exponent of a term of a density at a step
(`HistoryTests.BoundaryChangeStep.innerExponent_eq`).

* `HistoryTests.BoundaryChangeStep.isExponentPart_secondFamily`: the old terms of the second family.
* `StepWalkField.isExponentPart_layerTerm`: the terms of the operation in several layers, as functions of the pairs.
* `HistoryTests.BoundaryChangeStep.isExponentPart_rPart`: the `𝐑`-part, whose terms form two sets.
-/

open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace Blocks LatticePaths
open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RetainedUnit RetainedGauge RetainedVariational RelativeAverage WalkFamilies
open RetainedSmallField WalkLocal SequenceOperators

section Layer

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The move by the form `0`. -/
theorem movePair_zero {S : SeqDom} (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S)) : movePair hG V 0 = (V, current (PairConcrete.aC S) hG V) := by
  have e : expMul (PairConcrete.aC S) (0 : Form1 N (SequenceAverages.N0 S)) V = V := by
    funext μ x
    show expU ((Complex.I * PairConcrete.aC S) • (0 : Mat)) * V μ x = V μ x
    have h5 : expU (0 : Mat) = 1 := Units.ext (by rw [expU_val, NormedSpace.exp_zero, Units.val_one])
    rw [smul_zero, h5, one_mul]
  unfold movePair
  rw [e]

/-- **The hypotheses of `cor:layer-r-potentials` on a term**, as a function `f` of the pairs on its domain: it reads the domain, it is holomorphic and at
most `K` at the pairs of the moves with numbers less than `t_*`, and it is invariant at the real pairs of its domain `𝔇`, which is a condition on the
pairs on the domain. -/
structure LayerTerm (hG : G.LieInput) {S : SeqDom} {n : ℕ} {hn : n ≤ S.k} (U : Config N (SequenceAverages.N0 S)) (β ts : ℝ) (i : FinerIdx hn)
    (𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) (K : ℝ) : Prop where
  isConn : Cubes.IsConn i.2
  reads : ReadsOn i.dom f
  mem_congr : ∀ q q', SamePair S i.dom q q' → q ∈ 𝔇 → q' ∈ 𝔇
  holo : FieldFam hG S i.dom n β U ts 𝔇 f K
  inv : ∀ q ∈ 𝔇, IsRealPair G q → ∀ q', ∀ u : Site (SequenceAverages.N0 S) → (Mat)ˣ, (∀ x, u x ∈ G.carrier) →
    (∀ μ, ∀ x ∈ bondsOf (fineSet S i.dom) μ, q'.1 μ x = q.1.gauge u μ x) →
      (∀ μ x, IsInteriorBond S (fineSet S i.dom) μ x → q'.2 μ x = Ad (u x) (q.2 μ x)) → f q' = f q

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG rM F hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {g : ℝ} {𝒜 : Set 𝒢.Fld} {Bb ε : ℝ}
  {ℋ : 𝒢.Fld → Form1 N (SequenceAverages.N0 𝒢.S)}

/-- **The terms in several layers, as functions of the pairs, at the background of a step** (`cor:layer-r-potentials`), for configurations `V(A)` which are
gauge transforms of `e^{ia₀𝓗(A)}U` on the support. -/
theorem StepWalkField.isExponentPart_layerTerm (h : StepWalkField O g 𝒜 Bb ε ℋ) {m₁ R₁ : ℕ} {CS δ₀ : ℝ}
    (hsz : StepSizes 𝒢.S n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀) (hC₁₉ : 0 ≤ C₁₉) (hβ : 0 ≤ F.β) (hβ1 : F.β ≤ 1) (hL : 11 ≤ 𝒢.S.L) (hR : 8 ≤ 𝒢.S.R)
    {κ' : ℝ} (hκ : 5 * (kappaC + 6) ≤ κ') (hκp : 2 ^ 10 * κ' ≤ κp) {cζ : ℝ} (hcζ : 0 ≤ cζ)
    (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)) X, ZetaBounds 𝒢.S X n cζ (StepCubes.stepZeta 𝒢.S n k)) {ts η : ℝ}
    (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (𝒢.S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η) {T : Finset (FinerIdx hj.le)}
    {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S))}
    {f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ} {lay : FinerIdx hj.le → ℕ}
    {ϱ : Fin (n + 1) → ℝ} (hϱ : ∀ j, 0 ≤ ϱ j)
    (hlay : ∀ i ∈ T, lay i ≤ n ∧ ∀ x ∈ fineSet 𝒢.S i.dom, oldScale 𝒢.S n mw hmw' hC x ≤ lay i)
    (hterm : ∀ i ∈ T, LayerTerm hG 𝒢.D.U F.β ts i (𝔇 i) (f i) (ϱ i.1 * Real.exp (-(κ' * i.size)))) (hW : ∀ i ∈ T, fineSet 𝒢.S i.dom ⊆ 𝒢.W)
    {ε' : Fin (n + 1) → ℝ} (hε0 : ∀ j, 0 ≤ ε' j) (hε : ∀ i ∈ T, ((𝒢.S.L : ℝ) ^ 3 * layerOmega 𝒢.S F)
        ^ (n - lay i - 1) ≤ ε' i.1)
    {V : 𝒢.Fld → Config N (SequenceAverages.N0 𝒢.S)}
    (hV : ∀ A ∈ 𝒜, ∃ u : Site (SequenceAverages.N0 𝒢.S) → Matˣ, (∀ x, u x ∈ G.carrier) ∧
      ∀ μ x, x ∈ bondsOf 𝒢.W μ → V A μ x = (expMul (PairConcrete.aC 𝒢.S) (ℋ A) 𝒢.D.U).gauge u μ x)
    (hmem : ∀ A ∈ 𝒜, ∀ i ∈ T, (V A, current (PairConcrete.aC 𝒢.S) hG (V A)) ∈ 𝔇 i) :
    IsExponentPart 𝒜 κ' (2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) *
        ∑ j ∈ T.image Sigma.fst, (𝒢.S.L : ℝ) ^ (4 * (n - (j : ℕ))) * ε' j * ϱ j)
      (fun A => ∑ i ∈ T, (f i (V A, current (PairConcrete.aC 𝒢.S) hG (V A)) - f i (𝒢.D.U, current (PairConcrete.aC 𝒢.S) hG 𝒢.D.U)))
      fun Y A => layerPot O (Quad.move 𝒢.D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U)) g A T (fun i => moveFn hG 𝒢.D.U (f i))
        (fun i hi => ⟨(hterm i hi).isConn, fun _ _ hH => (hterm i hi).reads.moveFn _ hH⟩) Y := by
  refine h.isExponentPart_layer hsz hC₁₉ hβ hβ1 hL hR hκ hκp hcζ hζ hη0 hη hη₀ (Φ := fun i => moveFn hG 𝒢.D.U (f i)) hϱ hlay
    (fun i hi => (hterm i hi).isConn) (fun i hi H H' hH => ?_) (fun i hi => (hterm i hi).holo.formFam) hε0 hε (fun A hA i hi => ?_) fun i hi => ?_
  · have h1 : ∀ μ, ∀ x ∈ bondsOf (fineSet 𝒢.S i.dom) μ,
        expMul (PairConcrete.aC 𝒢.S) (projF hG 𝒢.S H) 𝒢.D.U μ x = expMul (PairConcrete.aC 𝒢.S) (projF hG 𝒢.S H') 𝒢.D.U μ x :=
      fun μ x hx => expMul_congr (by rw [projF_apply, projF_apply, hH μ x hx.1])
    exact (hterm i hi).reads _ _ h1 fun μ x hx => current_congr_interior hG h1 hx
  · -- `𝓗(A)` is the form of the transform of `V(A)`
    obtain ⟨u, hu, hVu⟩ := hV A hA
    set W : Config N (SequenceAverages.N0 𝒢.S) := (expMul (PairConcrete.aC 𝒢.S) (ℋ A) 𝒢.D.U).gauge u with hWdef
    have hs : SamePair 𝒢.S i.dom (V A, current (PairConcrete.aC 𝒢.S) hG (V A)) (W, current (PairConcrete.aC 𝒢.S) hG W) :=
      samePair_current hG fun μ x hx => hVu μ x ⟨hW i hi hx.1, hW i hi hx.2⟩
    have h2 : ∀ μ x, expMul (PairConcrete.aC 𝒢.S) (ℋ A) 𝒢.D.U μ x ∈ G.carrier := expMul_mem_carrier (a0 𝒢.S) (h.lie A hA) 𝒢.D.U_G
    have h3 : ∀ μ x, W μ x ∈ G.carrier := fun μ x => G.carrier.mul_mem (G.carrier.mul_mem (hu _) (h2 μ x)) (G.carrier.inv_mem (hu _))
    have hg : W.gauge (fun x => (u x)⁻¹) = expMul (PairConcrete.aC 𝒢.S) (ℋ A) 𝒢.D.U := gauge_gauge_inv _ u
    have hu' : ∀ x, (u x)⁻¹ ∈ G.carrier := fun x => G.carrier.inv_mem (hu x)
    have h4 := (hterm i hi).inv (W, current (PairConcrete.aC 𝒢.S) hG W) ((hterm i hi).mem_congr _ _ hs (hmem A hA i hi))
      ⟨h3, fun μ x => current_mem_lie hG (a0 𝒢.S) h3 μ x⟩ (movePair hG 𝒢.D.U (ℋ A)) (fun x => (u x)⁻¹) hu'
      (fun μ x _ => (congrFun (congrFun hg μ) x).symm) fun μ x _ => by
        show current (PairConcrete.aC 𝒢.S) hG (expMul (PairConcrete.aC 𝒢.S) (ℋ A) 𝒢.D.U) μ x = _
        rw [← hg, current_gauge_of_mem_carrier _ hG _ hu']
        rfl
    show f i (movePair hG 𝒢.D.U (projF hG 𝒢.S (ℋ A))) = _
    rw [projF_of_mem fun ν x => G.lie_subset_lieC (h.lie A hA ν x)]
    exact h4.trans ((hterm i hi).reads _ _ hs.1 hs.2).symm
  · show f i (movePair hG 𝒢.D.U (projF hG 𝒢.S 0)) = _
    rw [map_zero, movePair_zero]

end Layer

section Step

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k}
  {eM₁ R₂ : ℕ} {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ} {c : DensityConstants C G} {Dc : DensityCouplings N C}

variable {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ} {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))}
  (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW
    ΩD) (hL : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ)

/-- **The second family as a part of the exponent at a step** (Core, the proof of `prop:inner-exponent`, the hypothesis (b), which is
`cor:second-family-background`): the couplings `𝒞` have the families and the coefficients of the second kind. -/
theorem HistoryTests.BoundaryChangeStep.isExponentPart_secondFamily (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG)
    (hsep : t.label.IsNested) (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → t.label.IsCutoff j hj (t.action.cutoff j)) (Nt : ℕ)
    (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} (t.label.oldTermData hsep σ S.hLR hφ Nt).Nt) {ρ : RefNumbers} {α₀ α₁ E' : ℝ} {𝔫 : FluctNums}
    (𝒱 : LAPots 𝔫 S.P.hG R₀ P₀ ν κ mm H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc C.k n C.eM ρ α₀ α₁ 1)
    (𝒞 : StepCouplings ρ (hst.toStepGeometry hL Q hQ (t.label.oldTermData hsep σ S.hLR hφ Nt) hNt) α₀ α₁ E') (hE : 0 < E')
    (hT : ∀ j, 1 ≤ j → j ≤ n → (𝒞.T j).E = regularTermFamily (t.label.step σ S.hLR).toDomainSeq Dc.Ec j) (hβ : ∀ j, 1 ≤ j → j ≤ n → 𝒞.β j = Dc.βc j)
    (hargs : BgArgs (hst.toStepGeometry hL Q hQ (t.label.oldTermData hsep σ S.hLR hφ Nt) hNt).OD 𝒞.T
      (hst.toStepGeometry hL Q hQ (t.label.oldTermData hsep σ S.hLR hφ Nt) hNt).D.U)
    {Λ₀ : Finset (scaleGrid S.seqDom (n + 1)).Idx} (hΛ₀ : gset S.seqDom (n + 1) Λ₀ = stepO S.seqDom n) (hC : 0 ≤ 𝔫.C₁₀) (hεf : 0 ≤ 𝔫.εf)
    (s : CoordSetting G (r0 (hS S.seqDom) 𝔫.rM) (hS S.seqDom) S.seqDom.mT S.seqDom.k n)
    (hs : s.Vref = (hst.toStepGeometry hL Q hQ (t.label.oldTermData hsep σ S.hLR hφ Nt) hNt).D.Vn n) (hsc : ∀ c, c ∈ s.cset ↔ c ∈ cO S.seqDom n)
    (hsb : ∀ b, b ∈ s.bset ↔ b ∈ bO S.seqDom n) {𝒜 : Set (hst.toStepGeometry hL Q hQ (t.label.oldTermData hsep σ S.hLR hφ Nt) hNt).Fld}
    (h𝒜 : 𝒜 ⊆ {B | (hst.toStepGeometry hL Q hQ (t.label.oldTermData hsep σ S.hLR hφ Nt) hNt).IsRealField 𝒞.g 𝔫.εf B})
    (hmin : ∀ B ∈ 𝒜, SupportedMinimalField (oldSeq (hst.toStepGeometry hL Q hQ (t.label.oldTermData hsep σ S.hLR hφ Nt) hNt).S n) S.P.hG
      (hst.toStepGeometry hL Q hQ (t.label.oldTermData hsep σ S.hLR hφ Nt) hNt).W H.cubeTest.a₀v
      (movedData (hst.toStepGeometry hL Q hQ (t.label.oldTermData hsep σ S.hLR hφ Nt) hNt).S n
        (hst.toStepGeometry hL Q hQ (t.label.oldTermData hsep σ S.hLR hφ Nt) hNt).D.U (Bprime s ((𝒞.g : ℂ) • B)))
      (restrictSupport (oldSeq (hst.toStepGeometry hL Q hQ (t.label.oldTermData hsep σ S.hLR hφ Nt) hNt).S n)
        (hst.toStepGeometry hL Q hQ (t.label.oldTermData hsep σ S.hLR hφ Nt) hNt).W (S.oldField B))) :
      IsExponentPart 𝒜 κ (𝔫.C₁₀ * E' * 𝔫.εf * ((R₀.L : ℝ) ^ C.eM) ^ 𝔫.q)
        (fun B => ∑ᶠ (τ : OldTerm S.seqDom) (_ : τ.Mem (t.label.oldTermData hsep σ S.hLR hφ Nt)),
          (τ.value S.P.hG (t.label.oldTermData hsep σ S.hLR hφ Nt) (regularTermFamily (t.label.step σ S.hLR).toDomainSeq Dc.Ec) Dc.βc
              ((S.oldBackground (S.ofForm B)).toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) -
            τ.value S.P.hG (t.label.oldTermData hsep σ S.hLR hφ Nt) (regularTermFamily (t.label.step σ S.hLR).toDomainSeq Dc.Ec) Dc.βc
              (S.supportBackground.toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)))
        fun Y A => if Meets Λ₀ Y then secondPot 𝒱 𝒞 hE (gset S.seqDom n Y) A else 0 := by
  have hP := isExponentPart_second 𝒱 𝒞 hE hargs hΛ₀ hC hεf s hs hsc hsb h𝒜 (V := S.oldField) hmin
  refine ⟨fun B hB => (hP.sum B hB).trans (finsum_congr fun τ => finsum_congr fun hτ => ?_), hP.bound, hP.cont, hP.congr⟩
  rw [S.toStepGeometry_U h𝔱]
  exact congrArg₂ (fun a b : ℂ => a - b) (OldTerm.value_congr_family S.P.hG _ hT hβ hτ _) (OldTerm.value_congr_family S.P.hG _ hT hβ hτ _)

/-- **The `𝐑`-part of the exponent at a step** (Core, the proof of `prop:inner-exponent`, the hypothesis (c)): the terms with the property `p` satisfy the
hypotheses of `prop:r-potentials`, the others those of `cor:layer-r-potentials`; the pairs of the old background with its current lie in the domains. -/
theorem HistoryTests.BoundaryChangeStep.isExponentPart_rPart (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG)
    (OD : OldTermData S.seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
    {rM : ℝ} {F : WalkNums} {hj : n < S.seqDom.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}
    {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    {O : StepObjs S.P.hG rM F (S := (hst.toStepGeometry hL Q hQ OD hNt).S) hj hmw' hC (hst.toStepGeometry hL Q hQ OD hNt).ΩD
      (hst.toStepGeometry hL Q hQ OD hNt).Q (hst.toStepGeometry hL Q hQ OD hNt).D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {g : ℝ}
    {𝒜 : Set (hst.toStepGeometry hL Q hQ OD hNt).Fld} {Bb ε : ℝ}
    {ℋ : (hst.toStepGeometry hL Q hQ OD hNt).Fld → Form1 N (SequenceAverages.N0 (hst.toStepGeometry hL Q hQ OD hNt).S)}
    (h : StepWalkField O g 𝒜 Bb ε ℋ)
    (hmin : ∀ B ∈ 𝒜, SupportedMinimalField (oldSeq (hst.toStepGeometry hL Q hQ OD hNt).S n) S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).W H.cubeTest.a₀v
      (movedData (hst.toStepGeometry hL Q hQ OD hNt).S n (hst.toStepGeometry hL Q hQ OD hNt).D.U (Bprime O.σ ((g : ℂ) • B)))
      (restrictSupport (oldSeq (hst.toStepGeometry hL Q hQ OD hNt).S n) (hst.toStepGeometry hL Q hQ OD hNt).W (S.oldField B)))
    (hsimple : G.IsSimple) {m₁ R₁ : ℕ} {CS δ₀ : ℝ} (hsz : StepSizes S.seqDom n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀) (hC₁₉ : 0 ≤ C₁₉) (hβ : 0 ≤ F.β)
    (hβ1 : F.β ≤ 1) (hL11 : 11 ≤ C.L) (hR : 8 ≤ S.seqDom.R) {κ' : ℝ} (hκ : 5 * (kappaC + 6) ≤ κ') (hκp : 2 ^ 10 * κ' ≤ κp) {cζ : ℝ} (hcζ : 0 ≤ cζ)
    (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S.seqDom n)) X, ZetaBounds S.seqDom X n cζ (StepCubes.stepZeta S.seqDom n k)) {m : MoveNums} (hm : m.Good)
    {ts η : ℝ} (hη0 : 0 < η) (hη : 2 * η ≤ m.ts) (hη' : 2 * η ≤ ts) (hη₀ : 2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    (hη₀0 : FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    {ϱ : ℕ → ℝ} (hϱ : ∀ j, 0 ≤ ϱ j) (p : FinerIdx (S := S.seqDom) hj.le → Prop) {lay : FinerIdx (S := S.seqDom) hj.le → ℕ}
    (hfin : ∀ i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le, p i →
      FinerTerm S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).D.U F.β m i ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).pairSet i.2)
        ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).onPairs i.2) (ϱ i.1 * Real.exp (-(κ' * i.size))) ∧
      ∀ q q', SamePair S.seqDom i.dom q q' → q ∈ (t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).pairSet i.2 →
        q' ∈ (t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).pairSet i.2)
    (hlay : ∀ i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le, ¬ p i →
      LayerTerm S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).D.U F.β ts i ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).pairSet i.2)
        ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).onPairs i.2) (ϱ i.1 * Real.exp (-(κ' * i.size))) ∧
      lay i ≤ n ∧ ∀ x ∈ fineSet S.seqDom i.dom, oldScale S.seqDom n mw hmw' hC x ≤ lay i)
    {ε' : Fin (n + 1) → ℝ} (hε0 : ∀ j, 0 ≤ ε' j) (hε : ∀ i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le, ¬ p i →
      ((C.L : ℝ) ^ 3 * layerOmega S.seqDom F) ^ (n - lay i - 1) ≤ ε' i.1)
    (hW : ∀ i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le,
      fineSet S.seqDom i.dom ⊆ (hst.toStepGeometry hL Q hQ OD hNt).W)
    (hmem : ∀ B ∈ 𝒜, ∀ i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le,
      (S.oldField B, current (PairConcrete.aC S.seqDom) S.P.hG (S.oldField B)) ∈
        (t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).pairSet i.2) :
    ∀ {T₁ T₂ : Finset (FinerIdx (S := S.seqDom) hj.le)}, T₁ = (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le).filter p → T₂ = ((t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le).filter fun i => ¬ p i) →
      ∀ (hT₁ : ∀ i ∈ T₁, Cubes.IsConn i.2 ∧ ReadsOn i.dom ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).onPairs i.2))
      (hT₂ : ∀ i ∈ T₂, Cubes.IsConn i.2 ∧
        FormReads i.dom (moveFn S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).D.U ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).onPairs i.2))),
      IsExponentPart 𝒜 κ'
        (2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (1 + finerConst m.Λ (finerLam S.seqDom) m.T ((S.seqDom.L : ℝ) ^ S.seqDom.mM / 2)) * (η / m.ts) *
            ∑ j ∈ ((t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le).filter p).image Sigma.fst, ϱ j +
          2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) *
            ∑ j ∈ ((t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le).filter fun i => ¬ p i).image Sigma.fst,
              (S.seqDom.L : ℝ) ^ (4 * (n - (j : ℕ))) * ε' j * ϱ j)
        (fun B => t.action.rPart t.label (C.spacing 0) c.hG (S.oldBackground (S.ofForm B)).toConfig -
          t.action.rPart t.label (C.spacing 0) c.hG S.background.toConfig)
        fun Y A => finerPot O (Quad.move (hst.toStepGeometry hL Q hQ OD hNt).D.U (bgV S.P.hG (WalkFamilies.walkSeq S.seqDom n mw hmw' hC) (hst.toStepGeometry hL Q hQ OD hNt).D.U)) g A
            (Quad.move (hst.toStepGeometry hL Q hQ OD hNt).D.U (bgV S.P.hG (WalkFamilies.walkSeq S.seqDom n mw hmw' hC) (hst.toStepGeometry hL Q hQ OD hNt).D.U)).U
            T₁ (fun i => (t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).onPairs i.2)
            hT₁ Y +
          layerPot O (Quad.move (hst.toStepGeometry hL Q hQ OD hNt).D.U (bgV S.P.hG (WalkFamilies.walkSeq S.seqDom n mw hmw' hC) (hst.toStepGeometry hL Q hQ OD hNt).D.U)) g A
            T₂ (fun i => moveFn S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).D.U ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).onPairs i.2))
            hT₂ Y := by
  rintro _ _ rfl rfl hT₁ hT₂
  have hV : ∀ B ∈ 𝒜, ∃ u : Site (SequenceAverages.N0 S.seqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, u x ∈ G.carrier) ∧
      ∀ μ x, x ∈ bondsOf (hst.toStepGeometry hL Q hQ OD hNt).W μ →
        S.oldField B μ x = (expMul (PairConcrete.aC S.seqDom) (ℋ B) (hst.toStepGeometry hL Q hQ OD hNt).D.U).gauge u μ x :=
    fun B hB => let ⟨u, hu, _, hUn⟩ := (h.minimal B hB _ (hmin B hB)).1; ⟨u, hu, hUn⟩
  let T₁ : Finset (FinerIdx (S := S.seqDom) hj.le) := (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le).filter p
  let T₂ : Finset (FinerIdx (S := S.seqDom) hj.le) := (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le).filter fun i => ¬ p i
  have m₁ : ∀ i ∈ T₁, i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le ∧ p i := fun i hi => Finset.mem_filter.1 hi
  have m₂ : ∀ i ∈ T₂, i ∈ t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le ∧ ¬ p i := fun i hi => Finset.mem_filter.1 hi
  have h₁ := h.isExponentPart_finer hsimple hsz hC₁₉ hβ hβ1 (by omega : 9 ≤ C.L) hR hκ hκp hcζ hζ hm hη0 hη hη₀0
    (T := T₁) (ϱ := fun j => ϱ j) (fun j => hϱ j)
    (fun i hi => (hfin i (m₁ i hi).1 (m₁ i hi).2).1)
    (fun i hi => (hfin i (m₁ i hi).1 (m₁ i hi).2).2) (fun i hi => hW i (m₁ i hi).1) hV
    fun B hB i hi => hmem B hB i (m₁ i hi).1
  have h₂ := h.isExponentPart_layerTerm hsz hC₁₉ hβ hβ1 hL11 hR hκ hκp hcζ hζ hη0 hη' hη₀
    (T := T₂) (ϱ := fun j => ϱ j) (fun j => hϱ j)
    (fun i hi => (hlay i (m₂ i hi).1 (m₂ i hi).2).2)
    (fun i hi => (hlay i (m₂ i hi).1 (m₂ i hi).2).1) (fun i hi => hW i (m₂ i hi).1) hε0
    (fun i hi => hε i (m₂ i hi).1 (m₂ i hi).2) hV
    fun B hB i hi => hmem B hB i (m₂ i hi).1
  have h₃ := h₁.add h₂
  refine ⟨fun B hB => (h₃.sum B hB).trans ?_, h₃.bound, h₃.cont, h₃.congr⟩
  refine (Finset.sum_filter_add_sum_filter_not (t.action.rIdx t.label (t.label.step σ S.hLR).toDomainSeq hj.le) p _).trans ?_
  have h4 := t.action.rPart_sub_eq t.label (t.label.step σ S.hLR).toDomainSeq hj.le S.P.hG (PairConcrete.aC S.seqDom)
    (S.oldBackground (S.ofForm B)).toConfig S.background.toConfig
  have e : PairConcrete.aC S.seqDom = ((C.spacing 0 : ℝ) : ℂ) := congrArg _ (t.label.step σ S.hLR).toDomainSeq.a0_toSeqDom
  refine Eq.trans (Finset.sum_congr rfl fun i hi => congrArg (fun b : ℂ => (t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).onPairs i.2
    (S.oldField B, current (PairConcrete.aC S.seqDom) S.P.hG (S.oldField B)) - b) ?_) (h4.symm.trans
      (congrArg (fun a : ℂ => t.action.rPart t.label a c.hG (S.oldBackground (S.ofForm B)).toConfig - t.action.rPart t.label a c.hG S.background.toConfig) e))
  have hr : ReadsOn i.dom ((t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).onPairs i.2) := by
    by_cases hp : p i
    · exact (hfin i hi hp).1.reads
    · exact (hlay i hi hp).1.reads
  have hs : SamePair S.seqDom i.dom
      (S.supportBackground.toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0,
        current (PairConcrete.aC S.seqDom) S.P.hG (S.supportBackground.toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0))
      (S.background.toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0,
        current (PairConcrete.aC S.seqDom) S.P.hG (S.background.toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) :=
    samePair_current S.P.hG fun μ x hx => S.supportBackground_cast_apply (hW i hi hx.1) (hW i hi hx.2)
  exact (congrArg (fun U : Config N (SequenceAverages.N0 S.seqDom) => (t.action.rFam (t.label.step σ S.hLR).toDomainSeq hj.le i).onPairs i.2
    (U, current (PairConcrete.aC S.seqDom) S.P.hG U)) (S.toStepGeometry_U h𝔱 hst hL Q hQ OD hNt)).trans (hr _ _ hs.1 hs.2)

end Step

end CoreLean.WilsonLoop

end
