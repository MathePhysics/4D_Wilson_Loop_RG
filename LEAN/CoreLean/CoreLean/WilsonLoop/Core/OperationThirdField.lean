module

public import CoreLean.WilsonLoop.Core.DecayingForm
public import CoreLean.WilsonLoop.Core.FieldDecayAtSites
public import CoreLean.WilsonLoop.Core.ArgumentAdmissibleOnCubes
public import CoreLean.WilsonLoop.Core.BoundaryFieldWide
public import CoreLean.WilsonLoop.Core.FramedSourceFieldBounds
public import CoreLean.WilsonLoop.Core.InnerConfigOfRegular
public import CoreLean.WilsonLoop.Core.LinkDomains
public import CoreLean.WilsonLoop.Core.OperationCouplings
public import CoreLean.WilsonLoop.Core.OperationGluedFrame
public import CoreLean.WilsonLoop.Core.OperationPairMove
public import CoreLean.WilsonLoop.Core.OuterOperationMargins
public import CoreLean.WilsonLoop.Core.OuterRowSizes
public import CoreLean.WilsonLoop.Core.SecondBoundaryUnits
public import CoreLean.WilsonLoop.Core.SourceNumbers
public import CoreLean.WilsonLoop.Core.StepFailedNumbers
public import CoreLean.WilsonLoop.Core.ThirdConstraintOperation

/-!
# The third field of an operation at the glued pair

Core, `prop:membership-operation`, its third field: for small couplings the pair which is the second configuration outside `𝒲₂` and the configuration of the inner problem in `𝒲₂` has a frame in which the field `𝐇₁` is defined, with a small constraint field and a small source, and the field is small, also near the boundary of `Y₁`.

## Main statements

* `OperationFamily.mem_of_near_boundary`: the sites near the boundary of `Y₁` lie in `Y₂`, outside `𝒲₂` and the boxes.
* `OperationFamily.exists_components_near_boundary`: they are near the boundary of a union of components.
* `forSmall_widthDecay`: the decay over the distance `MR_na_n` is at most the threshold `ε_n`.
* `forSmall_thirdField`: **the third field over the points of a family with the second link**.

## References

* Core, `prop:membership-operation`, `lem:boundary-field-third`, `lem:glued-admissible`, `lem:cut-source-size`, `eq:third-constraint`.
-/

@[expose] public section

open Finset Metric

open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label Label.TermPieceChain Label.AreSmallOld Lattices SeqDom PairConcrete SequenceAverages Blocks Transports SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The sites near the boundary of `Y₁`** (Core, `lem:boundary-field-third`, `def:chain-pair`): a site within `a_n + 2` of one which is next to `Y₁` and within `7M_ca_n` of its complement lies in `Y₂`, and neither in `𝒲₂` nor in the box of a component. -/
theorem OperationFamily.mem_of_near_boundary {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationFamily G K T f c ϖ a C n) {y x : Site C.size} (hy : y ∈ siteNbhd S.D.Y₁ 1)
    (hy' : y ∈ siteNbhd S.D.Y₁ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n))) (hx : dinf y x ≤ C.L ^ n + 2) :
    x ∈ S.Y₂ ∧ x ∉ S.ℓ.chainNbhd S.ops S.ξ.treated 2 ∧ ∀ X ∈ S.ξ.treated, x ∉ S.ℓ.treatedBox (S.op n).toOperationParams X := by
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (S.hv.geometry.outerStageDomains (D := S.D) hpst).1
  have hYX : ∀ X ∈ S.ξ.treated, ((C.pi n S.t.1.label.ord_le).unionSites X ∩ S.D.Y₁).Nonempty → (C.pi n S.t.1.label.ord_le).unionSites X ⊆ S.D.Y₁ := by
    rw [hD₁]
    exact S.hv.geometry.outerPieceSaturated
  obtain ⟨p, hp, hyp⟩ : ∃ p ∈ S.D.Y₁, dinf y p ≤ 1 := mem_siteNbhd.1 hy
  obtain ⟨u, hu, hyu⟩ : ∃ u ∈ S.D.Y₁ᶜ, dinf y u ≤ 7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) := mem_siteNbhd.1 hy'
  have ha : 0 < C.L ^ n := Nat.pow_pos C.L_pos
  have hm : C.L ^ n ≤ (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) := Nat.le_mul_of_pos_left _ (Nat.pow_pos C.L_pos)
  have hT : (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) ≤ C.M * C.R n * C.L ^ n :=
    Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right C.L_pos S.A.𝔫.toBoundaryParams.eMc_le_eM).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos C.L_pos)))
  have hxy : dinf x y ≤ C.L ^ n + 2 := (dinf_comm x y).trans_le hx
  have hbox : ∀ X ∈ S.ξ.treated, x ∉ S.ℓ.treatedBox (S.op n).toOperationParams X := fun X hX hxb ↦ by
    obtain ⟨w, hw, hyw⟩ : ∃ w ∉ (C.pi n S.t.1.label.ord_le).unionSites X, dinf y w ≤ 7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) := by
      by_cases h : ((C.pi n S.t.1.label.ord_le).unionSites X ∩ S.D.Y₁).Nonempty
      · exact ⟨u, fun h' ↦ mem_compl.1 hu (hYX X hX h h'), hyu⟩
      · exact ⟨p, fun h' ↦ h ⟨p, mem_inter.2 ⟨h', hp⟩⟩, hyp.trans (by omega)⟩
    have h₁ : 10 * (C.M * C.R n * C.L ^ n) ≤ dinf x w - 1 := (S.A.h𝒳 X hX).distGE_treatedBox_compl x hxb w (mem_compl.2 hw)
    have h₂ : dinf x w ≤ dinf x y + dinf y w := dinf_triangle x y w
    omega
  refine ⟨?_, fun hxW ↦ ?_, hbox⟩
  · by_contra h
    have hp' : p ∈ (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le S.t.1.label.ord_le)).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites (pieceBase (fun X : S.ξ.treated ↦ X.val) S.A.D)) := S.hY₁ ▸ hD₁ ▸ hp
    have h₁ : 6 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < dinf p x := Label.TermPieceChain.outerStageDeep hpst hp' x h
    have h₂ : dinf p x ≤ dinf p y + dinf y x := dinf_triangle p y x
    have h₃ : dinf p y ≤ 1 := (dinf_comm p y).trans_le hyp
    omega
  · obtain ⟨X, hX, hxX⟩ : ∃ X ∈ S.ξ.treated, x ∈ S.ℓ.oldNbhd X ((S.op n).oldOrder n) 2 := mem_chainNbhd.1 hxW
    exact hbox X hX ((S.A.h𝒳 X hX).oldNbhd_oldOrder_three_subset_treatedBox (oldNbhd_mono (by norm_num) hxX))

/-- **The boundary of `Y₁` is near that of a union of components** (Core, `def:term-pieces`, `lem:boundary-field-third`): `Y₁` is the set of the cubes of side `ML^{-1}a_n` which touch such a union. -/
theorem OperationFamily.exists_components_near_boundary {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationFamily G K T f c ϖ a C n) {y : Site C.size} (hy : y ∈ siteNbhd S.D.Y₁ 1)
    (hy' : y ∈ siteNbhd S.D.Y₁ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n))) : ∃ (Y : Finset (C.pi n S.t.1.label.ord_le).Idx) (r : ℕ), IsUnionOfComponents S.ξ.treated Y ∧ r + 4 * C.L ^ n ≤ 2 * (C.M * C.L ^ n) ∧
      y ∈ siteNbhd ((C.pi n S.t.1.label.ord_le).unionSites Y) r ∧ y ∈ siteNbhd ((C.pi n S.t.1.label.ord_le).unionSites Y)ᶜ r := by
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le S.t.1.label.ord_le)).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites (pieceBase (fun X : S.ξ.treated ↦ X.val) S.A.D)) := (S.hv.geometry.outerStageDomains (D := S.D) hpst).1.trans S.hY₁
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le S.t.1.label.ord_le)).side := ⟨_, rfl⟩
  have ht₁ : 28 * t ≤ C.M * C.L ^ n := by
    have h₁ : C.M * C.L ^ n = C.L * C.L ^ (C.eM - 1 + n) := by
      have h₂ : C.eM = C.eM - 1 + 1 := by have h₃ : S.A.𝔫.toBoundaryParams.eMc + 2 ≤ C.eM := S.A.𝔫.toBoundaryParams.eMc_add_two_le; omega
      rw [CubeSystem.M, ← pow_add, ← pow_succ']
      congr 1
      omega
    rw [h₁, ht]
    exact Nat.mul_le_mul_right _ S.A.hL
  have hm₁ : 28 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) ≤ C.M * C.L ^ n := by
    rw [← mul_assoc]
    refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ S.A.hL).trans ?_)
    rw [CubeSystem.M, ← pow_succ']
    exact Nat.pow_le_pow_right C.L_pos (by have h₃ : S.A.𝔫.toBoundaryParams.eMc + 2 ≤ C.eM := S.A.𝔫.toBoundaryParams.eMc_add_two_le; omega)
  have ha : 0 < C.L ^ n := Nat.pow_pos C.L_pos
  have hm : C.L ^ n ≤ (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) := Nat.le_mul_of_pos_left _ (Nat.pow_pos C.L_pos)
  refine ⟨pieceBase (fun X : S.ξ.treated ↦ X.val) S.A.D, 2 * t + 7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n), S.hv.geometry.union_pieceDomain (σ := fun _ ↦ ∅) 0, by omega, ?_, ?_⟩
  · obtain ⟨p, hp, hyp⟩ : ∃ p ∈ S.D.Y₁, dinf y p ≤ 1 := mem_siteNbhd.1 hy
    obtain ⟨q, hq, hpq⟩ : ∃ q ∈ ((C.pi n S.t.1.label.ord_le).unionSites (pieceBase (fun X : S.ξ.treated ↦ X.val) S.A.D)), dinf p q ≤ t - 1 + t * 1 := mem_siteNbhd.1 (ht ▸ (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le S.t.1.label.ord_le)).enlargeSites_subset_siteNbhd 1 _ (hD₁ ▸ hp))
    have h₁ : dinf y q ≤ dinf y p + dinf p q := dinf_triangle y p q
    exact mem_siteNbhd.2 ⟨q, hq, by omega⟩
  · refine siteNbhd_mono (compl_subset_compl.2 ?_) (Nat.le_add_left _ _) hy'
    rw [hD₁]
    exact CubeGrid.subset_enlargeSites (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le S.t.1.label.ord_le)) 1 _

/-- **The decay over the distance `MR_na_n`** (Core, the proof of `prop:boundary-fields`, `e^{-δMR} ≤ ρ₀`): for small couplings it is at most the threshold `ε_n`, for every rate which is chosen before the couplings. -/
theorem forSmall_widthDecay (B : OperationBase G) {δ : OperationConstants G B → ℝ} (hδ : ∀ K, 0 < δ K) : ForSmallOperations B fun {K _ _ _ _ a C n} _ ↦ Real.exp (-(δ K * ((C.M : ℝ) * C.R n))) ≤ a.ε n := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  have hp : 0 < T.p₀ := by linarith only [h₁]
  have hL₁ : 1 ≤ B.L := (by norm_num : 1 ≤ 28).trans B.hL
  have hδK : 0 < δ K := hδ K
  refine ((forSmall_collar T hp (L := B.L) (M := B.L ^ K.e) hL₁ (Nat.one_le_pow _ _ hL₁) (c := δ K / B.L) (τ := 1) (by positivity) one_pos (ν := 0) le_rfl).and
    (forSmall_basic T hp (by linarith only [h₁, h₂]) h₃ one_pos 0)).mono fun a C h n S _ _ _ ↦ ?_
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by have h : S.old < n := S.lt; omega⟩
  have hmk : m < C.k := by
    have h' : n ≤ C.k := S.ℓ.ord_le
    omega
  have hCM : C.M = B.L ^ K.e := by rw [CubeSystem.M, S.hCL, S.hCe]
  have h₄ : ((C.L * C.M * C.R (m + 1) : ℕ) : ℝ) ^ 4 * Real.exp (-(δ K / B.L * (C.L * C.M * C.R (m + 1) : ℕ))) ≤ 1 * a.ε m ^ 2 := (h.1 S.hCL hCM m hmk).2.2
  have hε : 0 < a.ε m ∧ a.ε m ≤ 1 := ⟨(h.2.1 m hmk.le).2.2.1, (h.2.2.1 m hmk.le).2.1⟩
  have hx : (1 : ℝ) ≤ ((C.L * C.M * C.R (m + 1) : ℕ) : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast Nat.mul_pos (Nat.mul_pos C.L_pos (pow_pos C.L_pos _)) (pow_pos C.L_pos _))
  have h₅ : Real.exp (-(δ K / B.L * ((C.L * C.M * C.R (m + 1) : ℕ) : ℝ))) ≤ 1 * a.ε m ^ 2 := (le_mul_of_one_le_left (Real.exp_pos _).le hx).trans h₄
  have h₆ : δ K / B.L * ((C.L * C.M * C.R (m + 1) : ℕ) : ℝ) = δ K * ((C.M : ℝ) * C.R (m + 1)) := by
    push_cast
    rw [S.hCL]
    field_simp
  rw [h₆, one_mul] at h₅
  rw [hm]
  refine h₅.trans (le_trans ?_ (h.2.2.2.1 m (m + 1) (Nat.le_succ m) hmk))
  rw [pow_two]
  exact mul_le_of_le_one_right hε.1.le hε.2

/-- **The third field over the points of a family with the second link** (Core, `prop:membership-operation`, its third field; `lem:glued-admissible`, `lem:boundary-field-third`, `lem:cut-source-size`, `eq:third-constraint`): let the data `D_h` of the field of the chain be regular with the constant `a_⋆` in every treated component, let `v₀` and `A₀` be the gauges and the forms of the boxes, and let the pairs be those of an argument. For small couplings the glued pair of the second configuration and of the configuration `U₂` of the inner problem has a frame with the transformation `𝗄₂ = k₂ṽ⁻¹` and with values in `G^c`, which does not depend on the parameters of the field `𝐇₁`; it is bounded on `Y₂`, its transformation has `‖Ad_{𝗄₂}‖ ≤ 16` on the domain of the second link, and near the surface of `𝒲₂` its configuration is `e^{ia₀A}` with `a_h‖A‖ ≤ r_s` for a given `r_s > 0`. In this frame the field is defined at all parameters of the pieces, and its constraint field and its source are small for the factors up to `32`. The field has its values in `𝔤^c`, in the units of the layers it is at most a multiple of `(a_⋆ + ε_n + ρ₀(n)) e^{-½δ₅d}` outside of `𝒲₂`, for the distance `d` of the new sequence from the treated components (Core, `lem:kept-anchors`(i), in its proof), and near the boundary of `Y₁` it has the profile of the layers. -/
theorem forSmall_thirdField [ConnectedSpace G.carrier] (B : OperationBase G) (hβ : B.βd = 1 / 2) {A₀ : ArgumentNumbers} (hA₀ : A₀.Supplies B.hG B.L) {rs : ℝ} (hrs : 0 < rs) :
    ∃ (w₀ : ℕ) (e₀ : OperationConstants G B → ℕ) (D : OperationConstants G B → ℝ), (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ K.AreWalkNumbers w₀ → e₀ K.sizeFree ≤ K.e → S.A.E.label.ReadsCurrent → ∀ L : S.SecondLink,
      (∀ X ∈ S.ξ.treated, S.ℓ.IsBoxHalfRegular (S.op n) X S.A.𝔫 S.centre.oldField) →
      (∃ tΛ : ℝ, S.ℓ.IsSecondBoxes (S.op n) S.ξ.treated S.D.Y₂ ((1 + K.ν.βd) / 2) tΛ S.centre.base.toConfig L.h₀ L.v₀ L.A₀) →
          (∃ Cb : ℝ, S.toOperationSetting.IsArgumentFamily Cb S.𝒟 S.Yp (S.v Complex.I).f S.p S.Pz S.Fz) → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      let U₂ : Config N C.size := (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField).toConfig
      let c₂ : Config N C.size := S.config₂ ((y : ℂ) * Complex.I)
      let V₀ : ComplexData N C.toScales := S.centre.pairLabelData S.ops S.ξ.treated (S.args ((y : ℂ) * Complex.I)) S.Y₂
      let H₁ : PairFrame N C.size → (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) → Form1 N C.size := fun F s ↦ S.A.h𝒳.thirdField S.A.hL S.A.𝔫.toBoundaryParams S.D.Y₂ (pieceParameters S.D s).s₁ S.A.E.label V₀ F
      ∃ F : PairFrame N C.size, F.gauge = S.A.h𝒳.gluedGauge S.A.hL S.A.𝔫.toBoundaryParams S.D.Y₂ L.v₀ (L.k₂ ((y : ℂ) * Complex.I)) ∧ F.pairConfig = S.ℓ.cutPairConfig S.ops S.ξ.treated c₂ U₂ ∧
        (∀ μ x, F.pairEntry (C.spacing 0 : ℂ) μ x = S.ℓ.cutPairEntry S.ops S.ξ.treated S.A.𝔫.cubeTest.hG (S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.cubeTest.eMc (11 / 2)) c₂ U₂ (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG c₂) μ x) ∧
        (∀ μ x, F.config μ x ∈ G.complexified) ∧ F.IsBoundedOn G ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₂) ∧ (∀ x ∈ S.setting₂.Y, ∀ X : Matrix (Fin N) (Fin N) ℂ, ‖Ad (F.gauge x) X‖ ≤ 16 * ‖X‖) ∧
        (∃ A : Form1 N C.size, ∀ b ∈ bondsIn (S.ℓ.surfaceSites S.ops S.ξ.treated S.D.Y₂ S.A.𝔫.toBoundaryParams.eMc \ S.ℓ.chainNbhd S.ops S.ξ.treated 2), F.config b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing ((S.op n).oldOrder n) * ‖A b.1 b.2‖ ≤ rs) ∧ ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
          (∀ b : ℝ, 1 ≤ b → b ≤ 32 →
            (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label.shrink (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F (Cubes.shrink 1 S.D.Y₂) ∧
            (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F b
              (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ))) (S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated V₀ F.pairConfig)) ∧
          (∀ μ x, H₁ F s μ x ∈ G.lieC) ∧
          S.ℓ.toDomainSeq.IsDecayingForm G (S.A.h𝒳.chainNewSeq S.A.hL) (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)) (S.ℓ.treatedRegion S.ξ.treated) (D K * (S.aStar + a.ε n + S.Φ.ρ.ρ₀ n)) (S.A.E.label.θ / 4) (H₁ F s) ∧
          ∀ x ∈ S.setting₂.Y, x ∈ siteNbhd S.D.Y₁ 1 → x ∈ siteNbhd S.D.Y₁ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
            unitNorm ((SupportField.restrict S.setting₂.X S.centre.base).extend 1).toConfig (AdF1 F.gauge⁻¹ (H₁ F s)) ((S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁).D.spacingAt x) x +
              (S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁).unitHolder K.ν.βd ((SupportField.restrict S.setting₂.X S.centre.base).extend 1).toConfig (AdF1 F.gauge⁻¹ (H₁ F s)) x ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x := by
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  obtain ⟨w₀, D₂, hD₂, Hg⟩ : ∃ (w₀ : ℕ) (D : OperationConstants G B → ℝ), (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ K.AreWalkNumbers w₀ → S.A.E.label.ReadsCurrent → ∀ L : S.SecondLink,
          (∀ X ∈ S.ξ.treated, S.ℓ.IsBoxHalfRegular (S.op n) X S.A.𝔫 S.centre.oldField) →
          (∃ tΛ : ℝ, S.ℓ.IsSecondBoxes (S.op n) S.ξ.treated S.D.Y₂ ((1 + K.ν.βd) / 2) tΛ S.centre.base.toConfig L.h₀ L.v₀ L.A₀) →
          (∃ Cb : ℝ, S.toOperationSetting.IsArgumentFamily Cb S.𝒟 S.Yp (S.v Complex.I).f S.p S.Pz S.Fz) → ∀ y ∈ Set.Icc (-1 : ℝ) 1,
          let U₂ : Config N C.size := (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField).toConfig
          let c₂ : Config N C.size := S.config₂ ((y : ℂ) * Complex.I)
          ∃ F : PairFrame N C.size, F.gauge = S.A.h𝒳.gluedGauge S.A.hL S.A.𝔫.toBoundaryParams S.D.Y₂ L.v₀ (L.k₂ ((y : ℂ) * Complex.I)) ∧ F.pairConfig = S.ℓ.cutPairConfig S.ops S.ξ.treated c₂ U₂ ∧
            (∀ μ x, F.pairEntry (C.spacing 0 : ℂ) μ x = S.ℓ.cutPairEntry S.ops S.ξ.treated S.A.𝔫.cubeTest.hG (S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.cubeTest.eMc (11 / 2)) c₂ U₂ (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG c₂) μ x) ∧
            (∀ μ x, F.config μ x ∈ G.complexified) ∧ F.IsBoundedOn G ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₂) ∧ (∀ x ∈ S.setting₂.Y, ∀ X : Matrix (Fin N) (Fin N) ℂ, ‖Ad (F.gauge x) X‖ ≤ 16 * ‖X‖) ∧
            (∃ A' : Form1 N C.size, ∀ x ∈ S.setting₂.Y, (∀ μ, x + unit C.size μ ∈ S.setting₂.Y) → (∀ X ∈ S.ξ.treated, x ∉ S.ℓ.treatedBox (S.op n).toOperationParams X ∧ ∀ μ, x + unit C.size μ ∉ S.ℓ.treatedBox (S.op n).toOperationParams X) →
              (∀ μ, F.config μ x = expMul (C.spacing 0 : ℂ) A' S.centre.base.toConfig μ x ∧ S.setting₂.D.spacingAt x * ‖A' μ x‖ ≤ 1) ∧ ∀ i, S.setting₂.D.spacingAt x ^ 2 * ‖gradU (C.spacing 0 : ℂ) S.centre.base.toConfig A' i x‖ ≤ 1) ∧
            (∃ A : Form1 N C.size, ∀ b ∈ bondsIn (S.ℓ.surfaceSites S.ops S.ξ.treated S.D.Y₂ S.A.𝔫.toBoundaryParams.eMc \ S.ℓ.chainNbhd S.ops S.ξ.treated 2), F.config b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing ((S.op n).oldOrder n) * ‖A b.1 b.2‖ ≤ rs) ∧
            ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
              (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label.shrink (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F (Cubes.shrink 1 S.D.Y₂) ∧
              (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).DecaysFrom (S.ℓ.cutSourceNbhd S.ops S.ξ.treated) (F.config.cast (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).size_eq_N0) S.A.E.label.β (S.A.E.label.θ / 2) (D K * (S.aStar + a.ε n + S.Φ.ρ.ρ₀ n))
                ((S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).cubeForce S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))) := forSmall_gluedFrame B hβ hA₀ hrs
  obtain ⟨D₃, hD₃, Hc⟩ : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ S.SecondLink → ∀ U₂ : Config N C.size, S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField U₂ →
        ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ (eW : ℕ) (hw : eW ≤ C.eM) (c : LBond (S.ℓ.toDomainSeq.reblock eW hw).toSeqDom), (C.cells c.scale c.2.1).centre ((S.ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈ S.Y₂ →
          S.ℓ.thirdFieldRows hw S.ξ.treated (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.Y₂) (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ (y * Complex.I)) U₂) c ∈ G.lieC ∧
            c.ac * ‖S.ℓ.thirdFieldRows hw S.ξ.treated (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.Y₂) (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ (y * Complex.I)) U₂) c‖ ≤ D K * (a.ε n + S.Φ.ρ.ρ₀ n) := forSmall_thirdConstraint B
  obtain ⟨Cu, hCu, Hi⟩ : ∃ Cu : ℝ, 0 ≤ Cu ∧ ForSmallOperations B fun {_ _ _ _ _ _ _ n} S ↦ (∀ X ∈ S.ξ.treated, S.ℓ.IsBoxHalfRegular (S.op n) X S.A.𝔫 S.centre.oldField) →
        S.A.h𝒳.IsInnerRegular S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField (Cu * S.aStar) ∧ S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField (S.A.h𝒳.chainInnerField S.A.𝔫.toBoundaryParams S.A.hL S.centre.oldField).toConfig := forSmall_innerConfig B
  -- the constants
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : OperationConstants G B → ℝ, ∀ K, E₀ K = Real.exp (112 * K.κ₁) := ⟨_, fun _ ↦ rfl⟩
  have hE₀₀ (K : OperationConstants G B) : 0 < E₀ K := by rw [hE₀]; exact Real.exp_pos _
  obtain ⟨D, hD⟩ : ∃ D : OperationConstants G B → ℝ, ∀ K, D K = 16 * (siteDecayConst B.L K.Wc.C₁₉ (K.Wc.δ / 4) * (E₀ K * (16 * D₃ K + D₂ K) + E₀ K * D₂ K)) + 1 := ⟨_, fun _ ↦ rfl⟩
  have hsd (K : OperationConstants G B) : 0 ≤ siteDecayConst B.L K.Wc.C₁₉ (K.Wc.δ / 4) := siteDecayConst_nonneg B.L K.Wc.C₁₉_nonneg (K.Wc.δ / 4)
  have hD₀ (K : OperationConstants G B) : 0 < D K := by
    have h₁ : 0 ≤ siteDecayConst B.L K.Wc.C₁₉ (K.Wc.δ / 4) * (E₀ K * (16 * D₃ K + D₂ K) + E₀ K * D₂ K) := mul_nonneg (hsd K) (add_nonneg (mul_nonneg (hE₀₀ K).le (add_nonneg (mul_nonneg (by norm_num) (hD₃ K).le) (hD₂ K).le)) (mul_nonneg (hE₀₀ K).le (hD₂ K).le))
    linarith only [hD K, h₁]
  have hE₁ (K : OperationConstants G B) : 0 < 32 * E₀ K * (16 * D₃ K + D₂ K) := mul_pos (mul_pos (by norm_num) (hE₀₀ K)) (add_pos (mul_pos (by norm_num) (hD₃ K)) (hD₂ K))
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ₁ : OperationConstants G B → ℝ, ∀ K, τ₁ K = min (K.Wc.c₁₂ / (32 * E₀ K * (16 * D₃ K + D₂ K))) 1 := ⟨_, fun _ ↦ rfl⟩
  have hδ (K : OperationConstants G B) : 0 < τ₁ K / 3 := by rw [hτ₁]; exact div_pos (lt_min (div_pos K.Wc.c₁₂_pos (hE₁ K)) one_pos) (by norm_num)
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : OperationConstants G B → ℝ, ∀ K, Ξ K = boundaryFieldConst B.L K.Wc.C₁₉ (K.Wc.δ / 4) * E₀ K * (D₃ K + D₂ K) := ⟨_, fun _ ↦ rfl⟩
  have hΞ₀ (K : OperationConstants G B) : 0 ≤ Ξ K := by rw [hΞ]; exact mul_nonneg (mul_nonneg (boundaryFieldConst_nonneg B.L K.Wc.C₁₉_nonneg (K.Wc.δ / 4)) (hE₀₀ K).le) (add_pos (hD₃ K) (hD₂ K)).le
  have hτ₂ (K : OperationConstants G B) : 0 < K.cb / (Ξ K + 1) := div_pos K.hcb (by linarith only [hΞ₀ K])
  have hδw (K : OperationConstants G B) : 0 < K.Wc.δ / 64 := div_pos K.Wc.δ_pos (by norm_num)
  have haStar : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ S.aStar ≤ τ₁ K / 3 :=
    ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, τ₁ K / 3, le_rfl, one_pos, hδ K, fun T f c ϖ _ _ _ _ _ _ _ ↦ ⟨1 / 2, by norm_num, by norm_num, fun γ _ _ {a C} _ n S _ _ h ↦ h⟩⟩⟩
  refine ⟨w₀, fun K ↦ ⌈32 / K.Wc.δ⌉₊, D, hD₀, (((Hg.and Hc).and (Hi.and (haStar.and (forSmall_sizes B hδ)))).and (((forSmall_operationCouplings B hτ₂).and (forSmall_threshold_pos B)).and ((forSmall_widthDecay B hδw).and (forSmall_boxes B fun _ ↦ 8)))).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨Hg, Hc⟩, Hi, haS, _, hεn, hρn⟩, ⟨⟨_, hcoup, _⟩, hε₀⟩, hwd, hRn⟩ hW he hread L hreg hbox hA y hy U₂ c₂ V₀ H₁
  have hn : n ≤ C.k := S.ℓ.ord_le
  have hCL : C.L = B.L := S.hCL
  have hsup : S.A.E.IsSupplied K.Wc K.γw := S.hE
  have hβν : K.ν.βd = 1 / 2 := K.hν.2.2.2.2.trans hβ
  have hββ : S.A.E.label.β = K.ν.βd := hsup.label.β_eq.trans hβν.symm
  have hδ₀ : 0 < K.Wc.δ := K.Wc.δ_pos
  have hE₀K : 0 < E₀ K := hE₀₀ K
  have hκE : Real.exp (112 * S.A.κ) = E₀ K := by rw [S.hκ, hE₀]
  have hR₈ : 8 ≤ C.R n := by exact_mod_cast hRn n le_rfl
  -- the numbers
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ := hρ ▸ (hρn n le_rfl).1.1
  have hρδ : ρ ≤ τ₁ K / 3 := hρ ▸ (hρn n le_rfl).1.2
  have hερ : a.ε n ≤ K.cb / (Ξ K + 1) * ρ := hρ ▸ (hcoup n le_rfl).2
  have ha₀ : 0 ≤ S.aStar := S.hop.aStar_eq n ▸ (S.op n).aStar_pos.le
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = S.aStar + a.ε n + S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq, ← hρ]; linarith only [ha₀, hε₀, hρ₀]
  have hqτ : q ≤ τ₁ K := by rw [hq, ← hρ]; linarith only [haS, hεn, hρδ]
  have hq₁ : q ≤ 1 := hqτ.trans (by rw [hτ₁]; exact min_le_right _ _)
  obtain ⟨r₀, hr⟩ : ∃ r₀ : ℝ, r₀ = D₃ K * (a.ε n + S.Φ.ρ.ρ₀ n) := ⟨_, rfl⟩
  have hr₀ : 0 ≤ r₀ := by rw [hr, ← hρ]; exact mul_nonneg (hD₃ K).le (by linarith only [hε₀, hρ₀])
  have hrq : r₀ ≤ D₃ K * q := by rw [hr, hq]; exact mul_le_mul_of_nonneg_left (by linarith only [ha₀]) (hD₃ K).le
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = D₂ K * (S.aStar + a.ε n + S.Φ.ρ.ρ₀ n) := ⟨_, rfl⟩
  have hσq : σ = D₂ K * q := by rw [hσ, hq]
  have hσ₀ : 0 ≤ σ := by rw [hσq]; exact mul_nonneg (hD₂ K).le hq₀
  have hc₁₂ : S.A.E.label.c₁₂ = K.Wc.c₁₂ := hsup.label.c₁₂_eq
  have hsmall (b : ℝ) (hb₀ : 0 ≤ b) (hb : b ≤ 32) : b * Real.exp (112 * S.A.κ) * (16 * r₀ + σ) ≤ S.A.E.label.c₁₂ := by
    have h₁ : 16 * r₀ + σ ≤ (16 * D₃ K + D₂ K) * q := by rw [hσq]; linarith only [hrq]
    have h₂ : q ≤ K.Wc.c₁₂ / (32 * E₀ K * (16 * D₃ K + D₂ K)) := hqτ.trans (by rw [hτ₁]; exact min_le_left _ _)
    have h₃ : 32 * E₀ K * (16 * D₃ K + D₂ K) * q ≤ K.Wc.c₁₂ := (le_div_iff₀' (hE₁ K)).1 h₂
    have h₄ : b * E₀ K * (16 * r₀ + σ) ≤ 32 * E₀ K * ((16 * D₃ K + D₂ K) * q) := mul_le_mul (mul_le_mul_of_nonneg_right hb hE₀K.le) h₁ (add_nonneg (mul_nonneg (by norm_num) hr₀) hσ₀) (mul_nonneg (by norm_num) hE₀K.le)
    rw [hκE, hc₁₂]
    linarith only [h₃, h₄]
  -- the frame
  obtain ⟨F, hFg, hFc, hFe, hFm, hFB, hFA, ⟨A', hFO⟩, hFS, hFs⟩ : ∃ F : PairFrame N C.size, F.gauge = S.A.h𝒳.gluedGauge S.A.hL S.A.𝔫.toBoundaryParams S.D.Y₂ L.v₀ (L.k₂ ((y : ℂ) * Complex.I)) ∧ F.pairConfig = S.ℓ.cutPairConfig S.ops S.ξ.treated c₂ U₂ ∧
            (∀ μ x, F.pairEntry (C.spacing 0 : ℂ) μ x = S.ℓ.cutPairEntry S.ops S.ξ.treated S.A.𝔫.cubeTest.hG (S.ℓ.chainCutoff S.ops S.ξ.treated S.A.𝔫.cubeTest.eMc (11 / 2)) c₂ U₂ (current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG c₂) μ x) ∧
            (∀ μ x, F.config μ x ∈ G.complexified) ∧ F.IsBoundedOn G ((C.pi n S.t.1.label.ord_le).unionSites S.D.Y₂) ∧ (∀ x ∈ S.setting₂.Y, ∀ X : Matrix (Fin N) (Fin N) ℂ, ‖Ad (F.gauge x) X‖ ≤ 16 * ‖X‖) ∧
            (∃ A' : Form1 N C.size, ∀ x ∈ S.setting₂.Y, (∀ μ, x + unit C.size μ ∈ S.setting₂.Y) → (∀ X ∈ S.ξ.treated, x ∉ S.ℓ.treatedBox (S.op n).toOperationParams X ∧ ∀ μ, x + unit C.size μ ∉ S.ℓ.treatedBox (S.op n).toOperationParams X) →
              (∀ μ, F.config μ x = expMul (C.spacing 0 : ℂ) A' S.centre.base.toConfig μ x ∧ S.setting₂.D.spacingAt x * ‖A' μ x‖ ≤ 1) ∧ ∀ i, S.setting₂.D.spacingAt x ^ 2 * ‖gradU (C.spacing 0 : ℂ) S.centre.base.toConfig A' i x‖ ≤ 1) ∧
            (∃ A : Form1 N C.size, ∀ b ∈ bondsIn (S.ℓ.surfaceSites S.ops S.ξ.treated S.D.Y₂ S.A.𝔫.toBoundaryParams.eMc \ S.ℓ.chainNbhd S.ops S.ξ.treated 2), F.config b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing ((S.op n).oldOrder n) * ‖A b.1 b.2‖ ≤ rs) ∧
            ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
              (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label.shrink (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F (Cubes.shrink 1 S.D.Y₂) ∧
              (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).DecaysFrom (S.ℓ.cutSourceNbhd S.ops S.ξ.treated) (F.config.cast (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).size_eq_N0) S.A.E.label.β (S.A.E.label.θ / 2) (D₂ K * (S.aStar + a.ε n + S.Φ.ρ.ρ₀ n))
                ((S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).cubeForce S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))) :=
    Hg hW hread L hreg hbox hA y hy
  refine ⟨F, hFg, hFc, hFe, hFm, hFB, hFA, hFS, fun s hs ↦ ?_⟩
  obtain ⟨hdef', h𝔧⟩ : (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label.shrink (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F (Cubes.shrink 1 S.D.Y₂) ∧
      (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).DecaysFrom (S.ℓ.cutSourceNbhd S.ops S.ξ.treated) (F.config.cast (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).size_eq_N0) S.A.E.label.β (S.A.E.label.θ / 2) σ ((S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).cubeForce S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))) := by
    rw [hσ]
    exact hFs s hs
  have hdef : (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsCubeFieldDefined S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F (Cubes.shrink 1 S.D.Y₂) := hdef'.of_shrink
  have hsub : ((C.pi n S.t.1.label.ord_le).unionSites (CubeSystem.fieldCubes (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁)) ⊆ S.Y₂ := CubeGrid.unionSites_mono (hdef.parameters.fieldCubes_subset.trans (union_subset inter_subset_left (Cubes.shrink_subset 1 S.D.Y₂)))
  have hFB' : F.IsBoundedOn G ((C.pi n S.t.1.label.ord_le).unionSites (CubeSystem.fieldCubes (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁)) := hFB.mono hsub
  have h𝔟 : ∀ b : LBond (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).toSeqDom, (C.cells b.scale b.2.1).centre ((S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).lbondSite b) ∈ ((C.pi n S.t.1.label.ord_le).unionSites (CubeSystem.fieldCubes (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁)) → (S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated V₀ F.pairConfig) b ∈ G.lieC ∧ b.ac * ‖(S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated V₀ F.pairConfig) b‖ ≤ r₀ := fun b hb ↦ by
    rw [hr, hFc]
    exact Hc L U₂ (Hi hreg).2 y hy S.A.E.eW S.A.E.eW_le_eM b (hsub hb)
  have hdata (b : ℝ) (hb₀ : 0 ≤ b) (hb : b ≤ 32) : (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F b (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ))) (S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated V₀ F.pairConfig) :=
    DomainSeq.IsSmallCubeSource.of_isBoundedOn hFB' h𝔟 h𝔧 hb₀ hr₀ (hsmall b hb₀ hb)
  have hH : H₁ F s = (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).paramCubeSourceField S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ))) (S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated V₀ F.pairConfig) := rfl
  refine ⟨fun b hb hb' ↦ ⟨hdef', hdata b (zero_le_one.trans hb) hb'⟩, fun μ x ↦ ?_, fun b hb ↦ ?_, fun x hx hxY hxY' ↦ ?_⟩
  · -- the values
    rw [hH]
    by_cases hx : x ∈ ((C.pi n S.t.1.label.ord_le).unionSites (CubeSystem.fieldCubes (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁))
    · exact DomainSeq.paramCubeSourceField_mem_lieC (hFB'.mem_lieCStabilizer x hx) μ
    · rw [DomainSeq.paramCubeSourceField_apply_eq_zero hx μ]
      exact (G.lieCSubmodule S.A.𝔫.cubeTest.hG).zero_mem
  · -- the field on every bond, with the largest room for its data
    refine ⟨?_, fun r hr' ↦ ?_⟩
    · rw [hH]
      by_cases hx : b.2 ∈ ((C.pi n S.t.1.label.ord_le).unionSites (CubeSystem.fieldCubes (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁))
      · exact DomainSeq.paramCubeSourceField_mem_lieC (hFB'.mem_lieCStabilizer b.2 hx) b.1
      · rw [DomainSeq.paramCubeSourceField_apply_eq_zero hx b.1]
        exact (G.lieCSubmodule S.A.𝔫.cubeTest.hG).zero_mem
    have hbY : b.2 ∈ S.setting₂.Y := by
      obtain ⟨h₁, h₂⟩ : b.2 ∈ S.Y₂ ∧ b.2 ∈ S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport := mem_inter.1 (mem_bondsIn.1 hb).1
      exact mem_inter.2 ⟨mem_sdiff.2 ⟨h₁, mem_compl.1 (mem_inter.1 h₂).1⟩, (mem_inter.1 h₂).2⟩
    have hqpos : 0 < q := by rw [hq, ← hρ]; linarith only [ha₀, hε₀, hρ₀]
    have hDD : 0 < 16 * D₃ K + D₂ K := add_pos (mul_pos (by norm_num) (hD₃ K)) (hD₂ K)
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = E₀ K * (16 * D₃ K + D₂ K) * q := ⟨_, rfl⟩
    have hm₀ : 0 < m := by rw [hm]; exact mul_pos (mul_pos hE₀K hDD) hqpos
    obtain ⟨A, hA'⟩ : ∃ A : ℝ, A = K.Wc.c₁₂ / m := ⟨_, rfl⟩
    have hmc : 32 * m ≤ K.Wc.c₁₂ := by
      have k₁ : q ≤ K.Wc.c₁₂ / (32 * E₀ K * (16 * D₃ K + D₂ K)) := hqτ.trans (by rw [hτ₁]; exact min_le_left _ _)
      have k₂ : 32 * E₀ K * (16 * D₃ K + D₂ K) * q ≤ K.Wc.c₁₂ := (le_div_iff₀' (hE₁ K)).1 k₁
      rw [hm]
      linarith only [k₂]
    have hA₁ : 1 ≤ A := by rw [hA', le_div_iff₀ hm₀]; linarith only [hmc, hm₀]
    have hAm : A * m = K.Wc.c₁₂ := by rw [hA']; exact div_mul_cancel₀ K.Wc.c₁₂ hm₀.ne'
    have hcA : K.Wc.c₁₂ / A = m := by rw [div_eq_iff (one_pos.trans_le hA₁).ne', mul_comm]; exact hAm.symm
    have hsmallA : A * Real.exp (112 * S.A.κ) * (16 * r₀ + σ) ≤ S.A.E.label.c₁₂ := by
      have k₁ : 16 * r₀ + σ ≤ (16 * D₃ K + D₂ K) * q := by rw [hσq]; linarith only [hrq]
      have k₂ : A * E₀ K * (16 * r₀ + σ) ≤ A * E₀ K * ((16 * D₃ K + D₂ K) * q) := mul_le_mul_of_nonneg_left k₁ (mul_nonneg (zero_le_one.trans hA₁) hE₀K.le)
      have k₃ : A * E₀ K * ((16 * D₃ K + D₂ K) * q) = A * m := by rw [hm]; ring
      rw [hκE, hc₁₂, ← hAm, ← k₃]
      exact k₂
    have hdataA : (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).IsSmallCubeSource S.A.E.label (S.ℓ.labelFieldCentre S.ξ.treated S.D.Y₂) (pieceParameters S.D s).s₁ F A (S.A.h𝒳.smoothPairSource S.A.𝔫.toBoundaryParams S.A.hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ))) (S.ℓ.thirdFieldRows S.A.E.eW_le_eM S.ξ.treated V₀ F.pairConfig) :=
      DomainSeq.IsSmallCubeSource.of_isBoundedOn hFB' h𝔟 h𝔧 (zero_le_one.trans hA₁) hr₀ hsmallA
    obtain ⟨H, hHe⟩ : ∃ H : Form1 N C.size, H = H₁ F s := ⟨_, rfl⟩
    have h₁ : S.ℓ.toDomainSeq.spacingAt b.2 * ‖AdF1 F.gauge⁻¹ H b.1 b.2‖ ≤ siteDecayConst C.L S.A.E.label.C₁₉ S.A.E.label.θ * (S.A.E.label.c₁₂ / A + Real.exp (112 * S.A.κ) * σ) * Real.exp (-(S.A.E.label.θ / 4 * r)) := by
      rw [hHe]
      exact Label.AreSmallOld.spacingAt_mul_norm_thirdField_le (h𝒳 := S.A.h𝒳) (hL := S.A.hL) (𝔟 := S.A.𝔫.toBoundaryParams) (V₀ := V₀) hdef hA₁ hdataA hσ₀ h𝔧 b.1 b.2 hr'
    have h₂ : ‖H b.1 b.2‖ ≤ 16 * ‖AdF1 F.gauge⁻¹ H b.1 b.2‖ := by
      have h₃ : H b.1 b.2 = Ad (F.gauge b.2) (AdF1 F.gauge⁻¹ H b.1 b.2) := by rw [AdF1, Pi.inv_apply, ← Ad_mul, mul_inv_cancel, Ad_one]
      exact (congrArg norm h₃).trans_le (hFA b.2 hbY _)
    have h₃ : S.ℓ.toDomainSeq.spacingAt b.2 * ‖H b.1 b.2‖ ≤ S.ℓ.toDomainSeq.spacingAt b.2 * (16 * ‖AdF1 F.gauge⁻¹ H b.1 b.2‖) := mul_le_mul_of_nonneg_left h₂ (C.spacing_pos _).le
    rw [hκE, hsup.label.C₁₉_eq, hc₁₂, hcA] at h₁
    obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.exp (-(S.A.E.label.θ / 4 * r)) := ⟨_, rfl⟩
    have hg₀ : 0 ≤ g := hg ▸ (Real.exp_pos _).le
    have hθe : S.A.E.label.θ = K.Wc.δ / 4 := hsup.label.θ_eq
    have h₄ : 16 * (siteDecayConst B.L K.Wc.C₁₉ (K.Wc.δ / 4) * (m + E₀ K * σ)) ≤ D K * q := by
      rw [hD, hm, hσq]
      linarith only [hq₀]
    have h₅ : 16 * (siteDecayConst B.L K.Wc.C₁₉ (K.Wc.δ / 4) * (m + E₀ K * σ)) * g ≤ D K * q * g := mul_le_mul_of_nonneg_right h₄ hg₀
    rw [← hg, hθe, hCL] at h₁
    rw [← hq, ← hHe, ← hg]
    linarith only [h₁, h₃, h₅]
  · -- the field near the boundary of `Y₁`
    have hxn : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ n := S.ℓ.sc_le x
    have hnear : ∀ z, S.ℓ.toDomainSeq.toDomSeq.sc x ≠ 0 → dinf x z ≤ C.L ^ S.ℓ.toDomainSeq.toDomSeq.sc x + 2 → z ∈ S.setting₂.Y ∧ ∀ X ∈ S.ξ.treated, z ∉ S.ℓ.treatedBox (S.op n).toOperationParams X := fun z h₀ hz ↦ by
      obtain ⟨h₁, h₂, h₃⟩ : z ∈ S.Y₂ ∧ z ∉ S.ℓ.chainNbhd S.ops S.ξ.treated 2 ∧ ∀ X ∈ S.ξ.treated, z ∉ S.ℓ.treatedBox (S.op n).toOperationParams X := S.mem_of_near_boundary hxY hxY' (hz.trans (Nat.add_le_add_right (Nat.pow_le_pow_right C.L_pos hxn) 2))
      have h₄ : z ∈ S.ℓ.linkSupport := by
        refine Label.mem_linkSupport_of_mem_Ω S.ℓ.toDomainSeq NeZero.one_le subset_rfl (e' := 1) (by have h₅ : S.A.𝔫.toBoundaryParams.eMc + 2 ≤ C.eM := S.A.𝔫.toBoundaryParams.eMc_add_two_le; omega) (Nat.one_le_iff_ne_zero.2 h₀) (hxn.trans hn) (x := x) (S.ℓ.toDomainSeq.mem_toDomSeq_Ω.1 (S.ℓ.toDomainSeq.toDomSeq.mem_sc x)) ?_
        have h₅ : 0 < C.L ^ S.ℓ.toDomainSeq.toDomSeq.sc x := Nat.pow_pos C.L_pos
        have h₆ : 28 * C.L ^ S.ℓ.toDomainSeq.toDomSeq.sc x ≤ C.L * C.L ^ S.ℓ.toDomainSeq.toDomSeq.sc x := Nat.mul_le_mul_right _ S.A.hL
        rw [dinf_comm, pow_one]
        omega
      exact ⟨mem_inter.2 ⟨mem_sdiff.2 ⟨h₁, h₂⟩, h₄⟩, h₃⟩
    have hUe : EqOnBondsIn S.setting₂.X ((SupportField.restrict S.setting₂.X S.centre.base).extend 1).toConfig S.centre.base.toConfig := SupportField.eqOnBondsIn_toConfig_extend_restrict S.setting₂.X S.centre.base 1
    have hFU : (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).toDomSeq.sc x ≠ 0 → F.IsOverOn (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM) ((SupportField.restrict S.setting₂.X S.centre.base).extend 1).toConfig 1 A' (univ.filter fun z ↦ dinf x z ≤ C.L ^ (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).toDomSeq.sc x + 1) := fun h₀ ↦ by
      have hz (z : Site C.size) (hz : z ∈ univ.filter fun z ↦ dinf x z ≤ C.L ^ (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).toDomSeq.sc x + 1) : (∀ μ, ((SupportField.restrict S.setting₂.X S.centre.base).extend 1).toConfig μ z = S.centre.base.toConfig μ z) ∧ (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM).spacingAt z ≤ S.setting₂.D.spacingAt z ∧ (∀ μ, F.config μ z = expMul (C.spacing 0 : ℂ) A' S.centre.base.toConfig μ z ∧ S.setting₂.D.spacingAt z * ‖A' μ z‖ ≤ 1) ∧
          ∀ i, S.setting₂.D.spacingAt z ^ 2 * ‖gradU (C.spacing 0 : ℂ) S.centre.base.toConfig A' i z‖ ≤ 1 := by
        have h₁ : dinf x z ≤ C.L ^ S.ℓ.toDomainSeq.toDomSeq.sc x + 1 := (mem_filter.1 hz).2
        have h₂ : z ∈ S.setting₂.Y ∧ ∀ X ∈ S.ξ.treated, z ∉ S.ℓ.treatedBox (S.op n).toOperationParams X := hnear z h₀ (h₁.trans (Nat.le_succ _))
        have h₃ (μ : Fin 4) : z + unit C.size μ ∈ S.setting₂.Y ∧ ∀ X ∈ S.ξ.treated, z + unit C.size μ ∉ S.ℓ.treatedBox (S.op n).toOperationParams X := hnear (z + unit C.size μ) h₀ (by
          have h₄ : dinf x (z + unit C.size μ) ≤ dinf x z + dinf z (z + unit C.size μ) := dinf_triangle x z (z + unit C.size μ)
          have h₅ : dinf z (z + unit C.size μ) ≤ 1 := dinf_self_add_unit z μ
          omega)
        refine ⟨fun μ ↦ hUe (μ, z) (mem_bondsIn.2 ⟨S.setting₂.Y_subset_X h₂.1, S.setting₂.Y_subset_X (h₃ μ).1⟩), ?_, hFO z h₂.1 (fun μ ↦ (h₃ μ).1) fun X hX ↦ ⟨h₂.2 X hX, fun μ ↦ (h₃ μ).2 X hX⟩⟩
        exact C.toScales.spacing_monotone (DomainSeq.sc_le_sc_of_Ω_subset (D := S.setting₂.D) (D' := S.ℓ.toDomainSeq) S.A.h𝒳.Ω_subset_chainOldΩ z)
      refine ⟨fun z h μ ↦ ?_, fun z h μ ↦ ?_, fun z h i ↦ ?_⟩
      · rw [((hz z h).2.2.1 μ).1, expMul, expMul, (hz z h).1 μ]
      · exact (mul_le_mul_of_nonneg_right (hz z h).2.1 (norm_nonneg _)).trans ((hz z h).2.2.1 μ).2
      · have h₁ : gradU (C.spacing 0 : ℂ) ((SupportField.restrict S.setting₂.X S.centre.base).extend 1).toConfig A' i z = gradU (C.spacing 0 : ℂ) S.centre.base.toConfig A' i z := by rw [gradU, gradU, Dfw, Dfw, (hz z h).1 i.1]
        rw [h₁]
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (C.spacing_pos _).le (hz z h).2.1 2) (norm_nonneg _)).trans ((hz z h).2.2.2 i)
    obtain ⟨Y, r, hYu, hrn, hxr, hxr'⟩ : ∃ (Y : Finset (C.pi n S.t.1.label.ord_le).Idx) (r : ℕ), IsUnionOfComponents S.ξ.treated Y ∧ r + 4 * C.L ^ n ≤ 2 * (C.M * C.L ^ n) ∧ x ∈ siteNbhd ((C.pi n S.t.1.label.ord_le).unionSites Y) r ∧ x ∈ siteNbhd ((C.pi n S.t.1.label.ord_le).unionSites Y)ᶜ r := S.exists_components_near_boundary hxY hxY'
    have hSr : S.A.h𝒳.IsSourceRegion S.A.hL (S.ℓ.componentInterior · 1) (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM) := S.A.h𝒳.isSourceRegion_componentInterior S.A.hL S.A.E.eW_le_eM ((by norm_num : 7 ≤ 8).trans hR₈) le_rfl one_le_two
    obtain ⟨𝔖, h𝔖, h𝔖X⟩ : ∃ 𝔖 : LocalisedSetting (S.A.E.eW_le_eM.trans C.eM_le_mT) (27 * C.L ^ (C.eM - S.A.E.eW)) (S.A.E.eW_le_eM.trans C.eM_le_mT) (27 * C.L ^ (C.eM - S.A.E.eW)), 𝔖.D = (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM) ∧ 𝔖.X = (S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁).X :=
      ⟨⟨(S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM), (S.ℓ.toDomainSeq.reblock S.A.E.eW S.A.E.eW_le_eM), ∅, (S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁).X, fun _ ↦ subset_rfl, fun z hz ↦ absurd hz (notMem_empty z)⟩, rfl, rfl⟩
    have hWd : ∀ X ∈ S.ξ.treated, DistGE (C.R n * (C.M * C.L ^ n)) (S.ℓ.componentInterior X 1) ((C.pi n S.t.1.label.ord_le).unionSites X)ᶜ := fun X _ ↦ by
      have h₁ : C.R n * (C.M * C.L ^ n) = 1 * (C.M * C.R n * C.L ^ n) := by ring
      rw [h₁]
      exact distGE_componentInterior X 1
    have hM₃₂ : 32 ≤ K.Wc.δ * C.M := by
      have h₁ : 32 / K.Wc.δ ≤ (K.e : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 he)
      have h₂ : (K.e : ℝ) ≤ C.M := by
        rw [CubeSystem.M, S.hCL, S.hCe]
        exact Nat.cast_le.2 (Nat.lt_pow_self ((by norm_num : 1 < 28).trans_le B.hL)).le
      exact (div_le_iff₀' hδ₀).1 (h₁.trans h₂)
    have h₁ : unitNorm ((SupportField.restrict S.setting₂.X S.centre.base).extend 1).toConfig (AdF1 F.gauge⁻¹ (H₁ F s)) (𝔖.D.spacingAt x) x + 𝔖.unitHolder S.A.E.label.β ((SupportField.restrict S.setting₂.X S.centre.base).extend 1).toConfig (AdF1 F.gauge⁻¹ (H₁ F s)) x ≤
        boundaryFieldConst C.L S.A.E.label.C₁₉ S.A.E.label.θ * Real.exp (112 * S.A.κ - S.A.E.label.θ / 8 * ((C.R n - 2) * C.M)) * (r₀ + Real.exp (-(S.A.E.label.θ / 4 * 0)) * σ) * (1 / 4) ^ (n - 𝔖.D.toDomSeq.sc x) := by
      rw [hH]
      exact hSr.unit_paramCubeSourceField_le_of_distGE hWd hrn hYu (by rw [hββ, hβν]; norm_num) (by rw [hsup.label.θ_eq]; linarith only [hM₃₂]) hdef hFB' h𝔟 (fun _ hc ↦ exists_mem_bondsMeeting_of_thirdFieldRows_ne_zero hc) hr₀ ((SupportField.restrict S.setting₂.X S.centre.base).extend 1).isGaugeField_toConfig le_rfl hFU 𝔖 h𝔖 hxr hxr' hσ₀ h𝔧
        (fun v hv ↦ S.A.h𝒳.exists_mem_of_mem_cutSourceNbhd (fun X hX ↦ S.A.h𝒳.oldNbhd_three_subset_componentInterior hX one_le_two) hv) (q := 0) (fun _ _ _ _ ↦ DomainSeq.siteDist_nonneg _ _ _) (by have h₂ := hsmall 1 zero_le_one (by norm_num); rwa [one_mul] at h₂)
    have hsc : 𝔖.D.toDomSeq.sc x = (S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁).D.toDomSeq.sc x := by rw [h𝔖]; rfl
    have hspa : 𝔖.D.spacingAt x = (S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁).D.spacingAt x := congrArg C.spacing hsc
    have hsc' : 𝔖.D.toDomSeq.sc x = S.ℓ.toDomainSeq.toDomSeq.sc x := hsc
    rw [LocalisedSetting.unitHolder_eq_of_sc_eq h𝔖X hsc, hspa, hββ, hsc', hsup.label.C₁₉_eq, hsup.label.θ_eq, mul_zero, neg_zero, Real.exp_zero, one_mul, hCL, sub_eq_add_neg, Real.exp_add, hκE] at h₁
    refine h₁.trans ?_
    obtain ⟨i, hi⟩ : ∃ i : ℕ, i = (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x := ⟨_, rfl⟩
    have hin : i ≤ n := hi ▸ (S.A.h𝒳.chainNewSeq S.A.hL).sc_le_of_notMem (by simp [chainNewSeq_Ω_succ (h𝒳 := S.A.h𝒳) (hL := S.A.hL)])
    have hji : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ i := hi ▸ DomainSeq.sc_le_sc_of_Ω_subset (D := S.A.h𝒳.chainNewSeq S.A.hL) (D' := S.ℓ.toDomainSeq) hSr.subset x
    change _ ≤ K.cb * (2⁻¹ ^ (n - (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x) * S.Φ.ρ.ρ₀ ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x))
    rw [← hi]
    have h₂ : (1 / 4 : ℝ) ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc x) ≤ (1 / 4) ^ (n - i) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h₃ : (1 / 4 : ℝ) ^ (n - i) * ρ ≤ 2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i := hρ ▸ S.hΦ.valid.quarter_pow_mul_le hin
    have h₄ : Real.exp (-(K.Wc.δ / 4 / 8 * ((C.R n - 2) * C.M))) ≤ a.ε n := by
      refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans hwd
      have h₅ : (8 : ℝ) ≤ C.R n := by exact_mod_cast hR₈
      have h₆ : (C.R n : ℝ) / 2 * C.M ≤ (C.R n - 2) * C.M := mul_le_mul_of_nonneg_right (by linarith only [h₅]) (Nat.cast_nonneg _)
      have h₇ : K.Wc.δ / 4 / 8 * ((C.R n : ℝ) / 2 * C.M) ≤ K.Wc.δ / 4 / 8 * ((C.R n - 2) * C.M) := mul_le_mul_of_nonneg_left h₆ (by positivity)
      linarith only [h₇]
    obtain ⟨Bc, hBc⟩ : ∃ Bc : ℝ, Bc = boundaryFieldConst B.L K.Wc.C₁₉ (K.Wc.δ / 4) := ⟨_, rfl⟩
    have hBc₀ : 0 ≤ Bc := hBc ▸ boundaryFieldConst_nonneg B.L K.Wc.C₁₉_nonneg (K.Wc.δ / 4)
    have h₅ : r₀ + σ ≤ D₃ K + D₂ K := by
      have h₆ : D₃ K * q ≤ D₃ K := mul_le_of_le_one_right (hD₃ K).le hq₁
      have h₇ : D₂ K * q ≤ D₂ K := mul_le_of_le_one_right (hD₂ K).le hq₁
      rw [hσq]
      linarith only [hrq, h₆, h₇]
    have h₆ : Ξ K * a.ε n ≤ K.cb * ρ := by
      have h₇ : 0 < Ξ K + 1 := by linarith only [hΞ₀ K]
      have h₈ : (Ξ K + 1) * a.ε n ≤ (Ξ K + 1) * (K.cb / (Ξ K + 1) * ρ) := mul_le_mul_of_nonneg_left hερ h₇.le
      have h₉ : (Ξ K + 1) * (K.cb / (Ξ K + 1) * ρ) = K.cb * ρ := by rw [← mul_assoc, mul_div_cancel₀ K.cb h₇.ne']
      linarith only [h₈, h₉, hε₀]
    rw [← hBc]
    calc Bc * (E₀ K * Real.exp (-(K.Wc.δ / 4 / 8 * ((C.R n - 2) * C.M)))) * (r₀ + σ) * (1 / 4) ^ (n - S.ℓ.toDomainSeq.toDomSeq.sc x)
        ≤ Bc * (E₀ K * a.ε n) * (D₃ K + D₂ K) * (1 / 4) ^ (n - i) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ hE₀K.le) hBc₀) h₅ (add_nonneg hr₀ hσ₀) (mul_nonneg hBc₀ (mul_nonneg hE₀K.le hε₀.le))) h₂ (by positivity) (mul_nonneg (mul_nonneg hBc₀ (mul_nonneg hE₀K.le hε₀.le)) (add_pos (hD₃ K) (hD₂ K)).le)
      _ = Ξ K * a.ε n * (1 / 4) ^ (n - i) := by rw [hΞ, ← hBc]; ring
      _ ≤ K.cb * ρ * (1 / 4) ^ (n - i) := mul_le_mul_of_nonneg_right h₆ (by positivity)
      _ = K.cb * ((1 / 4) ^ (n - i) * ρ) := by ring
      _ ≤ K.cb * (2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i) := mul_le_mul_of_nonneg_left h₃ K.hcb.le

end CoreLean.WilsonLoop

end
