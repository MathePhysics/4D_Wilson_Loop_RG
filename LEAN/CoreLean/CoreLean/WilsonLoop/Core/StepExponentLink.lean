module

public import CoreLean.WilsonLoop.Core.StepIdentityLink
public import CoreLean.WilsonLoop.Core.StepRestParts
public import CoreLean.WilsonLoop.Core.SecondFamilyPart
public import CoreLean.WilsonLoop.Core.StepInnerBackground
public import CoreLean.WilsonLoop.Core.WeightLink

@[expose] public section

/-!
# The exponent of the inner integral of a term at a step

Core (`BALABAN_CORE.tex`), the proof of `prop:inner-exponent`: the exponent `Θ(A)` of `eq:inner-exponent` is the sum of the remainder `𝐏^{(n)}(g_n; A)` with
the old terms of the first family, of the old terms of the second family, of the action with the weight `-(g_n(·)⁻² - g_n⁻²)`, of the terms of the
operation, and of the boundary terms and relic terms.

* `HistoryTests.BoundaryChangeStep.ofForm`: a form as a function on the bonds of the step.
* `nearWeight`: a weight cut to the sites near `Ω₁`; the difference of the weighted actions of two fields which agree off `Ω₁` does not change.
* `HistoryTests.BoundaryChangeStep.innerExponent_eq`: the five parts.
* `HistoryTests.BoundaryChangeStep.isExponentPart_couplingWeight`: the part of the weight.
-/

open Matrix Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace Blocks LatticePaths
open Lattices SeqDom SequenceIndex SequenceAverages MultiscaleAverages RetainedUnit RetainedGauge RetainedVariational RelativeAverage WalkFamilies
open RetainedSmallField WalkLocal

/-! ### The weight near `Ω₁` -/

section Weight

variable {N : ℕ} [NeZero N] {m : ℕ} [NeZero m]

/-- The weight `w` at the sites within the distance `2` of `O`, and zero at the others. -/
def nearWeight (O : Finset (Site m)) (w : Site m → ℝ) : Site m → ℝ := fun x => if ∃ y ∈ O, dinf x y ≤ 2 then w x else 0

theorem abs_nearWeight_le (O : Finset (Site m)) (w : Site m → ℝ) (x : Site m) : |nearWeight O w x| ≤ |w x| := by
  unfold nearWeight
  split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

/-- The difference of the weighted actions of two fields which agree on the bonds without an end in `O`. -/
theorem weightedAction_sub_eq_nearWeight (O : Finset (Site m)) (w : Site m → ℝ) {U V : Config N m}
    (h : ∀ μ x, x ∉ O → x + unit _ μ ∉ O → U μ x = V μ x) :
    weightedAction w U - weightedAction w V = weightedAction (nearWeight O w) U - weightedAction (nearWeight O w) V := by
  have h1 : actionW (w - nearWeight O w) U = actionW (w - nearWeight O w) V :=
    actionW_congr_of_weight (W := {x | x ∉ O}) (fun x hx μ ν _ => by
      have h2 : ¬ ∃ y ∈ O, dinf x y ≤ 2 := fun h3 => hx (by
        show w x - nearWeight O w x = 0
        rw [nearWeight, ite_eq_left h3, sub_self])
      have h4 : ∀ z, dinf x z ≤ 2 → z ∉ O := fun z hz hO => h2 ⟨z, hO, hz⟩
      have e1 : ∀ (z : Site m) μ, dinf z (z + unit _ μ) ≤ 1 := fun z μ => (dinf_comm _ _).trans_le (dinf_add_unit z μ)
      exact ⟨h4 x (by rw [dinf_self]; exact Nat.zero_le _), h4 _ ((e1 x μ).trans one_le_two), h4 _ ((e1 x ν).trans one_le_two),
        h4 _ ((dinf_triangle _ (x + unit _ μ) _).trans (Nat.add_le_add (e1 x μ) (e1 _ ν)))⟩)
      fun μ x hx => h μ x hx.1 hx.2
  have h2 : weightedAction w U - weightedAction (nearWeight O w) U = weightedAction w V - weightedAction (nearWeight O w) V :=
    (weightedAction_sub _ _ U).symm.trans ((show weightedAction (w - nearWeight O w) U = weightedAction (w - nearWeight O w) V from h1).trans
      (weightedAction_sub _ _ V))
  linear_combination h2

/-- The plaquettes at the sites at which the cut weight does not vanish have their corners within the distance `4` of `O`. -/
theorem plaqIn_of_nearWeight {O : Finset (Site m)} {w : Site m → ℝ} {W : Set (Site m)} (hW : ∀ x, ∀ y ∈ O, dinf x y ≤ 4 → x ∈ W) {x : Site m}
    (hx : nearWeight O w x ≠ 0) (μ ν : Fin 4) : PlaqIn W μ ν x := by
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ O, dinf x y ≤ 2 := by
    by_contra h
    exact hx (ite_eq_right h)
  have h1 : dinf (x + unit _ μ) y ≤ 3 := (dinf_triangle _ x _).trans (Nat.add_le_add (dinf_add_unit x μ) hxy)
  have h2 : dinf (x + unit _ ν) y ≤ 3 := (dinf_triangle _ x _).trans (Nat.add_le_add (dinf_add_unit x ν) hxy)
  exact ⟨hW _ y hy (hxy.trans (by norm_num)), hW _ y hy (h1.trans (by norm_num)), hW _ y hy (h2.trans (by norm_num)),
    hW _ y hy ((dinf_triangle _ (x + unit _ μ) _).trans (Nat.add_le_add (dinf_add_unit _ ν) h1))⟩

end Weight

namespace HistoryTests.BoundaryChangeStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n}
  {hk : n < C.k} {σ : ℓ.StepChoice hk} {eM₁ R₂ : ℕ}

/-! ### Forms and functions on the bonds of the step -/

/-- **A form as a function on the bonds of the step** with values in `𝔤`, the left inverse of `fieldForm`. -/
def ofForm (S : H.BoundaryChangeStep eM₁ R₂ σ)
    (B : Form1 N (nn (hS (ℓ.stepSeq S.hLR σ.region).toSeqDom) (ℓ.stepSeq S.hLR σ.region).toSeqDom.mT (ℓ.stepSeq S.hLR σ.region).toSeqDom.k n)) :
    S.unitBonds → LieSpace S.P.hG :=
  lieRestrict S.P.hG S.unitBonds (Form1.cast ((ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk) B)

omit [NeZero N] in
theorem ofForm_fieldForm (S : H.BoundaryChangeStep eM₁ R₂ σ) (A : S.unitBonds → LieSpace S.P.hG) : S.ofForm (S.fieldForm A) = A := by
  unfold ofForm fieldForm
  rw [Form1.cast_cast, Form1.cast_rfl, lieRestrict_lieForm]

/-- A form with values in `𝔤` on the bonds `𝖻^*(𝒪)` is the form of its function. -/
theorem fieldForm_ofForm (S : H.BoundaryChangeStep eM₁ R₂ σ)
    {B : Form1 N (nn (hS (ℓ.stepSeq S.hLR σ.region).toSeqDom) (ℓ.stepSeq S.hLR σ.region).toSeqDom.mT (ℓ.stepSeq S.hLR σ.region).toSeqDom.k n)}
    (hB : ∀ μ x, B μ x ∈ G.lie) (h₀ : ∀ μ x, (μ, x) ∉ bStarO (ℓ.stepSeq S.hLR σ.region).toSeqDom n → B μ x = 0) : S.fieldForm (S.ofForm B) = B := by
  have e := (ℓ.stepSeq S.hLR σ.region).nn_toSeqDom_eq_L_mul_cellNum hk
  have key : lieForm S.P.hG S.unitBonds (lieRestrict S.P.hG S.unitBonds (Form1.cast e B)) = Form1.cast e B := by
    refine lieForm_lieRestrict (fun b _ => ?_) fun μ x hx => ?_
    · obtain ⟨z, hz⟩ := Site.cast_surjective e b.2
      rw [← hz, Form1.cast_apply_cast]
      exact hB _ z
    · obtain ⟨z, rfl⟩ := Site.cast_surjective e x
      rw [Form1.cast_apply_cast]
      refine h₀ μ z fun hb => hx ?_
      have h1 := S.bondsOf_unitBonds
      exact h1.symm.subset hb
  unfold fieldForm ofForm
  rw [key, Form1.cast_cast, Form1.cast_rfl]

/-! ### The two backgrounds on the support -/

/-- The background on the support is the background at the bonds of the support. -/
theorem supportBackground_apply (S : H.BoundaryChangeStep eM₁ R₂ σ) {μ : Fin 4} {x : Site C.size} (h₁ : x ∈ S.W.sites) (h₂ : x + unit _ μ ∈ S.W.sites) :
    S.supportBackground μ x = S.background μ x := by
  unfold supportBackground
  rw [SupportField.extend_of_mem _ _ (mem_bondsIn.2 ⟨h₁, h₂⟩)]
  rfl

/-- The same on the lattice of the sequence. -/
theorem supportBackground_cast_apply (S : H.BoundaryChangeStep eM₁ R₂ σ) {μ : Fin 4} {x : Site (SequenceAverages.N0 S.seqDom)}
    (h₁ : x ∈ Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' (S.W.sites : Set (Site C.size)))
    (h₂ : x + unit _ μ ∈ Site.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 '' (S.W.sites : Set (Site C.size))) :
    S.supportBackground.toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 μ x =
      S.background.toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 μ x := by
  obtain ⟨z, rfl⟩ := Site.cast_surjective (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 x
  rw [Config.cast_apply_cast, Config.cast_apply_cast]
  have h3 : z + unit _ μ ∈ S.W.sites := Site.cast_mem_image_cast.1 (by rw [Site.cast_add_unit]; exact h₂)
  exact congrArg (fun g : G.carrier => (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (S.supportBackground_apply (Site.cast_mem_image_cast.1 h₁) h3)

/-- The configuration of the setting of a step is the background on the support, for the transports of the mean. -/
theorem toStepGeometry_U (S : H.BoundaryChangeStep eM₁ R₂ σ) (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) {R₀ : SeqDom}
    {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ} {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))}
    (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW
      ΩD) (hL : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ)
    (OD : OldTermData S.seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt) :
    (hst.toStepGeometry hL Q hQ OD hNt).D.U = S.supportBackground.toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0 := by
  have hbgX : SupportField.restrict S.W.sites S.background = axialMinimiser H.cubeTest.hr (ℓ.step σ S.hLR).toDomainSeq S.W.sites H.cubeTest.hG
      (TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG) H.cubeTest.a₀v H.cubeTest.a₁v (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) := by
    rw [background, HistoryTests.stepMinimiser, stepBackgroundField, SupportField.restrict_extend, h𝔱]
  rw [supportBackground, hbgX]
  rfl

end HistoryTests.BoundaryChangeStep

/-! ### The parts of the exponent of a term -/

section Term

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k}
  {eM₁ R₂ : ℕ} {t : CoreTerm C G n} {σ : t.label.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ) (c : DensityConstants C G) (Dc : DensityCouplings N C)

/-- The algebra of the parts. -/
theorem exponent_parts_aux {p w w' e e' r r' b b' k k' s₁ s₂ v v' : ℂ} (h₁ : e - e' = s₁ + s₂) (h₂ : w - w' = v - v') :
    p + (-w + e + r + b + k) - (-w' + e' + r' + b' + k') = (p + s₁) + (s₂ + (-v + v') + (r - r') + ((b + k) - (b' + k'))) := by
  linear_combination h₁ - h₂

/-- **The exponent of the inner integral in parts** (Core, the proof of `prop:inner-exponent`): the remainder with the old terms of the first family; the old
terms of the second family; the weight, cut to the sites near `Ω₁`; the terms of the operation; the boundary terms and the relic terms. -/
theorem HistoryTests.BoundaryChangeStep.innerExponent_eq (h : t.label.IsNested)
    (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → t.label.IsCutoff j hj (t.action.cutoff j)) (Nt : ℕ)
    (hW : SupportCollar S.seqDom (Site.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 '' (S.W.sites : Set (Site C.size))))
    (x : t.Field) {A : S.unitBonds → LieSpace S.P.hG}
    (hA : ∀ (μ : Fin 4) (x : Site C.size), x ∉ (t.label.step σ S.hLR).toDomainSeq.Ω 1 → x + unit _ μ ∉ (t.label.step σ S.hLR).toDomainSeq.Ω 1 →
      S.oldBackground A μ x = S.background μ x) :
    S.innerExponent t c Dc x A =
      (S.fluctRemainder A + ∑ᶠ (τ : OldTerm S.seqDom) (_ : τ.Mem (t.label.oldTermData h σ S.hLR hφ Nt)),
        (τ.value S.P.hG (t.label.oldTermData h σ S.hLR hφ Nt) (regularTermFamily (t.label.step σ S.hLR).toDomainSeq Dc.E) Dc.β
            ((S.oldBackground A).toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) -
          τ.value S.P.hG (t.label.oldTermData h σ S.hLR hφ Nt) (regularTermFamily (t.label.step σ S.hLR).toDomainSeq Dc.E) Dc.β
            (S.supportBackground.toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0))) +
      (∑ᶠ (τ : OldTerm S.seqDom) (_ : τ.Mem (t.label.oldTermData h σ S.hLR hφ Nt)),
          (τ.value S.P.hG (t.label.oldTermData h σ S.hLR hφ Nt) (regularTermFamily (t.label.step σ S.hLR).toDomainSeq Dc.Ec) Dc.βc
              ((S.oldBackground A).toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0) -
            τ.value S.P.hG (t.label.oldTermData h σ S.hLR hφ Nt) (regularTermFamily (t.label.step σ S.hLR).toDomainSeq Dc.Ec) Dc.βc
              (S.supportBackground.toConfig.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0)) +
        (-weightedAction (nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n)) (S.oldBackground A).toConfig +
          weightedAction (nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n)) S.background.toConfig) +
        (t.action.rPart t.label (C.spacing 0) c.hG (S.oldBackground A).toConfig - t.action.rPart t.label (C.spacing 0) c.hG S.background.toConfig) +
        ((t.action.boundaryPart t.label (C.spacing 0) c.hG (S.oldBackground A).toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams (S.oldBackground A)) +
            t.action.relicPart t.label (C.spacing 0) c.hG (S.oldBackground A).toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams (S.oldBackground A))) -
          (t.action.boundaryPart t.label (C.spacing 0) c.hG S.background.toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams S.background) +
            t.action.relicPart t.label (C.spacing 0) c.hG S.background.toConfig (t.fluct x) (t.pending x)
              (t.formation.boundaryFields c.boundaryParams S.background)))) := by
  have h1 := Label.regularPart_sub_eq h σ S.hLR t.action Dc S.P.hG hφ Nt hW (S.oldBackground A).toConfig (V := S.background.toConfig)
    (V' := S.supportBackground.toConfig) fun μ y hy =>
      (S.supportBackground_cast_apply hy.1 hy.2).symm
  rw [show PairConcrete.aC S.seqDom = ((C.spacing 0 : ℝ) : ℂ) from congrArg _ (t.label.step σ S.hLR).toDomainSeq.a0_toSeqDom] at h1
  have h2 := weightedAction_sub_eq_nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n)
    (U := (S.oldBackground A).toConfig) (V := S.background.toConfig) fun μ x h₁ h₂ =>
      congrArg (fun g : G.carrier => (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hA μ x h₁ h₂)
  unfold HistoryTests.BoundaryChangeStep.innerExponent CoreTerm.reducedExponentAt
  exact exponent_parts_aux h1 h2

/-- **The old background at a form** of the fluctuation, on the lattice of the sequence. -/
def HistoryTests.BoundaryChangeStep.oldField {ℓ : Label C n} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)
    (B : Form1 N (nn (hS S.seqDom) S.seqDom.mT S.seqDom.k n)) : Config N (SequenceAverages.N0 S.seqDom) :=
  (S.oldBackground (S.ofForm B)).toConfig.cast (ℓ.step σ S.hLR).toDomainSeq.size_eq_N0

section Parts

variable {S} {R₀ : SeqDom} {P₀ : DerivedConstants S.P.hG R₀.L} {ν : SettingNumbers} {κ mm B₃ εBF cloc ε₁ : ℝ} {ΩD : Set (Tor (ellT S.seqDom.L S.seqDom.mT))}
  (hst : S.W.IsStepSupport H.cubeTest.hr S.P.hG H.cubeTest.a₀v H.cubeTest.a₁v B₃ εBF cloc (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁ n ν.mc ν.mw ν.RW
    ΩD) (hL : C.L = R₀.L) (Q : PairSetting S.P.hG S.seqDom) (hQ : Q.HasNumbers P₀ ν κ)
  (OD : OldTermData S.seqDom n) (hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt)
  {rM : ℝ} {F : WalkNums} {hj : n < S.seqDom.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S.seqDom n).mM} {hC : RetainedBaseCells (oldSeq S.seqDom n) mw}
  {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs S.P.hG rM F (S := (hst.toStepGeometry hL Q hQ OD hNt).S) hj hmw' hC (hst.toStepGeometry hL Q hQ OD hNt).ΩD (hst.toStepGeometry hL Q hQ OD hNt).Q
    (hst.toStepGeometry hL Q hQ OD hNt).D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {g : ℝ} {𝒜 : Set (hst.toStepGeometry hL Q hQ OD hNt).Fld} {Bb ε : ℝ}
  {ℋ : (hst.toStepGeometry hL Q hQ OD hNt).Fld → Form1 N (SequenceAverages.N0 (hst.toStepGeometry hL Q hQ OD hNt).S)}

include hst in
/-- **The weight `-(g_n(·)⁻² - g_n⁻²)` as a part of the exponent at a step** (Core, the proof of `prop:inner-exponent`, the hypothesis (d)). -/
theorem HistoryTests.BoundaryChangeStep.isExponentPart_couplingWeight (h𝔱 : H.𝔱 = TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG)
    (hsep : t.label.IsNested) (hφ : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → t.label.IsCutoff j hj (t.action.cutoff j)) (h : StepWalkField O g 𝒜 Bb ε ℋ)
    (hmin : ∀ B ∈ 𝒜, SupportedMinimalField (oldSeq (hst.toStepGeometry hL Q hQ OD hNt).S n) S.P.hG (hst.toStepGeometry hL Q hQ OD hNt).W H.cubeTest.a₀v
      (movedData (hst.toStepGeometry hL Q hQ OD hNt).S n (hst.toStepGeometry hL Q hQ OD hNt).D.U (Bprime O.σ ((g : ℂ) • B)))
      (restrictSupport (oldSeq (hst.toStepGeometry hL Q hQ OD hNt).S n) (hst.toStepGeometry hL Q hQ OD hNt).W (S.oldField B)))
    {m₁ R₁ : ℕ} {CS δ₀ : ℝ} (hsz : StepSizes S.seqDom n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀) (hC₁₉ : 0 ≤ C₁₉) (hβ : 0 ≤ F.β) (hL9 : 9 ≤ C.L)
    (hR : 8 ≤ S.seqDom.R) {κ' : ℝ} (hκ : 1 ≤ κ') (hκp : 2 ^ 10 * κ' ≤ κp) {cζ : ℝ} (hcζ : 0 ≤ cζ)
    (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S.seqDom n)) X, ZetaBounds S.seqDom X n cζ (StepCubes.stepZeta S.seqDom n k)) (hα0 : 0 ≤ cloc)
    (hα : Real.sqrt N * ((C.L : ℝ) ^ 2 * cloc) ≤ 1 / 512)
    (hsm : (2 + cζ) * (1 / 5 * (C.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb) ≤ 1 / 512) {βw : ℝ} (hβw : 0 ≤ βw)
    (hg : ∀ j < n, |(Dc.coupling j ^ 2)⁻¹ - (Dc.coupling (j + 1) ^ 2)⁻¹| ≤ βw) :
      IsExponentPart 𝒜 κ' (2 ^ 50 * PolymerGrid.D7 * ((S.seqDom.L : ℝ) ^ S.seqDom.mM) ^ 4 * (S.seqDom.L : ℝ) ^ 8 * βw *
        weightRho S.seqDom cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb) *
          (Real.sqrt N * ((S.seqDom.L : ℝ) ^ 2 * cloc) + 10 * weightRho S.seqDom cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb)))
        (fun B => -weightedAction (nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n))
              (S.oldBackground (S.ofForm B)).toConfig +
            weightedAction (nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n)) S.background.toConfig)
        fun Y A => weightedPot O (Quad.move (hst.toStepGeometry hL Q hQ OD hNt).D.U (bgV S.P.hG (WalkFamilies.walkSeq S.seqDom n mw hmw' hC) (hst.toStepGeometry hL Q hQ OD hNt).D.U)) g A
          (fun x => nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1) (couplingWeight Dc.coupling t.action.cutoff n)
            (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm)) Y := by
  have h4 : ∀ x, ∀ y ∈ (t.label.step σ S.hLR).toDomainSeq.Ω 1, dinf x y ≤ 4 → x ∈ (S.W.sites : Set (Site C.size)) := fun x y hy hxy =>
    hst.near x y hy (hxy.trans ((by omega : 4 ≤ C.L).trans (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _))))
  have hpl := fun {x} hx μ ν => plaqIn_of_nearWeight (w := couplingWeight Dc.coupling t.action.cutoff n) (x := x) h4 hx μ ν
  have hP := h.isExponentPart_weight (w := fun x => nearWeight ((t.label.step σ S.hLR).toDomainSeq.Ω 1)
      (couplingWeight Dc.coupling t.action.cutoff n) (x.cast (t.label.step σ S.hLR).toDomainSeq.size_eq_N0.symm))
    hsz hC₁₉ hβ hL9 hR hκ hκp hcζ hζ hα0 (hst.toStepGeometry hL Q hQ OD hNt).field_bounds hα hsm hβw
    (fun x => (abs_nearWeight_le _ _ _).trans (Label.abs_couplingWeight_le hsep σ S.hLR hφ hg hβw hmw' hC x))
    (fun x hx μ ν _ => by
      obtain ⟨z, rfl⟩ := Site.cast_surjective (t.label.step σ S.hLR).toDomainSeq.size_eq_N0 x
      rw [Site.cast_cast, Site.cast_rfl] at hx
      exact (LatticePaths.plaqIn_image_cast _).2 (hpl hx μ ν))
    (V := S.oldField) (fun B hB => by
      obtain ⟨u, -, -, hu⟩ := (h.minimal B hB _ (hmin B hB)).1
      exact ⟨u, hu⟩)
  refine ⟨fun B hB => (hP.sum B hB).trans (congrArg₂ (fun a b : ℂ => -a + b) (actionW_cast _ _ _) ?_), hP.bound, hP.cont, hP.congr⟩
  rw [S.toStepGeometry_U h𝔱]
  refine (actionW_cast _ _ _).trans (actionW_congr_of_weight (fun x hx μ ν _ => hpl hx μ ν) fun μ x hx => ?_)
  exact congrArg (fun g : G.carrier => (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (S.supportBackground_apply hx.1 hx.2)

end Parts

end Term

end WilsonLoop

end CoreLean

end
