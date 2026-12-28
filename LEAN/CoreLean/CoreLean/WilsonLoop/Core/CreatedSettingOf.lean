module

public import CoreLean.OldFamilyFull
public import CoreLean.WilsonLoop.Core.OldTermDomain
public import CoreLean.WilsonLoop.Core.StepRepReal

@[expose] public section

/-!
# The hypotheses on the terms of the operation along a family of representatives

`prop:r-potentials-pairs` and `lem:space-bounds` (Core, `BALABAN_CORE.tex`): along a holomorphic family of representatives with one gauge field the
hypotheses (a) and (b) on the old terms follow from the conditions of the space of pairs, and the hypothesis (c) is that the moved pairs lie in the
domains of the terms.

* `FluctStep.CreatedInput.IsReady`: the conditions on the numbers and on the old terms which do not depend on the pair.
* `RepFam.forms`: the forms `(A', K, ψ, p)` of the members of a family of representatives.
* `RepFam.createdSetting`: the hypotheses `CreatedSetting` along the family.
* `RepFam.createdFam`: the family as a family at which the new term is formed.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational LatticePaths RelativeAverage
open CoreLean.WilsonLoop (pairForms BaseForms FinerIdx MoveNums CreatedSetting IsOldTerm MovesInto QWeights TrivTerm layerOmega quadPair pairMove pairFn)

variable {N : ℕ} [NeZero N]

theorem finiteDimensional_coord {G : GaugeGroup N} (hG : G.LieInput) (T S : SeqDom) :
    FiniteDimensional ℂ (QuadCoord hG (S := T) × Form1 N (SequenceAverages.N0 S)) := inferInstance

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞}
  {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

/-- **The conditions on the numbers and on the old terms** which do not depend on the pair (`prop:r-potentials-pairs`, `lem:step-radii`). -/
structure CreatedInput.IsReady (I : X.CreatedInput O) : Prop where
  simple : G.IsSimple
  L11 : 11 ≤ 𝒢.S.L
  βd_eq : 𝒢.Q.βd = F.β
  β_nonneg : 0 ≤ F.β
  β_le : F.β ≤ 1
  Lω : (𝒢.S.L : ℝ) ^ 3 * layerOmega 𝒢.S 𝔫.mw F ≤ 1
  α_nonneg : 0 ≤ I.α
  α_le : 6 * (𝒢.S.L : ℝ) ^ 3 * I.α ≤ 1
  good : I.m.GoodPair
  ϱ_nonneg : ∀ j, 0 ≤ I.ϱ j
  η_pos : 0 < I.η
  η₀_le : 2 * (𝒢.S.L : ℝ) ^ 3 * WilsonLoop.FieldNums.η₀ X.hmw X.hC F κp C₁₉ I.Bb ≤ I.η
  cζ_nonneg : 0 ≤ I.cζ
  zeta : ∀ (k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)) W, ZetaBounds 𝒢.S W n I.cζ (StepCubes.stepZeta 𝒢.S n k)
  one_le : ∀ i ∈ I.T, 1 ≤ (i.1 : ℕ)
  /-- (a): the terms in the new region lie in the last layer -/
  layer : ∀ i ∈ I.T, coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ X.ΛF → ∀ x ∈ RetainedSmallField.fineSet 𝒢.S i.dom, WilsonLoop.oldScale 𝒢.S n 𝔫.mw X.hmw X.hC x ≤ n
  old : ∀ i ∈ I.T, IsOldTerm G i.dom (I.𝔇 i) (I.f i) (I.ϱ i.1 * Real.exp (-(κ * i.size)))
  triv : ∀ i ∈ I.T, (i.1 : ℕ) < n → ∃ w : QWeights, w.Le N I.m.Λ ∧
    TrivTerm hG i.dom i.1 F.β w (I.𝔇 i) (I.f i) (I.ϱ i.1 * Real.exp (-(κ * i.size)))
  rows_small : 16 * Real.exp (112 * κp) * I.Bb ≤ c₁₂
  /-- the rows of the form of the step are holomorphic (`exists_analyticAt_rowsOf`) -/
  rows_holo : ∀ (U₁ : Config N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC))) {w₀ : QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)}
    {A₀ : Fd N 𝒢.S n} {X₁ Z₁ : Finset (scaleGrid 𝒢.S n).Idx}, WilsonLoop.FieldData O U₁ (liftQ hG w₀) 𝒞.g A₀ X₁ Z₁ → (∀ μ y, ‖A₀ μ y‖ < 5 / 3 * I.t) →
      AnalyticAt ℂ (fun p : QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) × Fd N 𝒢.S n =>
        rowsOf (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n 𝔫.mw X.hmw X.hC (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC X₁)) (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC Z₁))
          (rowsQ 𝒢.S n 𝔫.mw X.hmw X.hC hG O.σ.cset O.σ.bset 𝔫.rM 𝒞.g (Quad.move U₁ (liftQ hG p.1)) p.2)) (w₀, A₀)

/-- **The conditions on the radii of the space of the new terms** (`lem:space-bounds`): the numbers `t₁`, `t_A` of the pairs in the unit `a_n` are small. -/
structure CreatedInput.RadiiLe (I : X.CreatedInput O) (Br a₀ a₁ : ℝ) : Prop where
  tJ₀ : a₀ ≤ 𝒢.S.L * I.m.tJ
  tJ₁ : a₁ ≤ 𝒢.S.L * I.m.tJ
  α₀ : a₀ ≤ 𝒢.S.L * I.α
  α₁ : a₁ ≤ 𝒢.S.L * I.α
  b₀ : a₀ ≤ I.b₀
  b₁ : a₁ ≤ I.b₁
  tA : 6 * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * Br * a₀ ≤ 𝒢.S.L * I.m.tA

/-- The set of a term lies in the union of the cubes of `Z`. -/
theorem CreatedInput.dom_subset {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {i : FinerIdx 𝒢.step.lt_k.le}
    (hi : coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ Z) : i.dom ⊆ gset 𝒢.S (n + 1) Z :=
  i.dom_subset_natural.trans (((gset_subset_iff 𝒢.step.lt_k.le).2 (WilsonLoop.cover_enlargeIter_subset (WilsonLoop.side_dvd i.1) 3 i.2)).trans
    ((WilsonLoop.gset_enlarge_subset 𝒢.step.lt_k _).trans ((gset_subset_iff 𝒢.step.lt_k).2 hi)))

namespace RepFam

variable {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {m : ℕ} {D : Set (Fin m → ℂ)} (f : X.RepFam Z m D)

/-- The forms `(A', K, ψ, p)` of the members of the family. -/
def forms (z : Fin m → ℂ) : BaseForms N 𝒢.S := pairForms 𝒢.S (X.gs Z) (f.A' z) (f.K z) (f.ψ z) (f.p z)

/-- The forms give the pair and have the numbers of the space. -/
theorem forms_spec {z : Fin m → ℂ} (hz : z ∈ D) :
    (∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ, pairConfig 𝒢.S (f.q z) μ x = (f.forms z).cfg (X.Ur f.U) μ x) ∧
      (∀ μ x, IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ x → formValue 𝒢.S (X.gs Z) (f.q z).2 μ x = (f.forms z).second (X.Ur f.U) μ x) ∧
      ∀ W ⊆ X.gs Z, WilsonLoop.BaseNums G 𝒢.S W (n + 1) 𝒢.Q.βd (max f.a₁ f.a₀) (X.Ur f.U) (f.forms z) :=
  WilsonLoop.PairConditions.pairForms_spec (f.rep z hz).rep.conditions f.radii.pos₀.le (f.rep z hz).div X.two_lt

variable {I : X.CreatedInput O}

/-- The quadruple of a member of the family gives the pair of the forms on the set of a term. -/
theorem quad_agree {z : Fin m → ℂ} (hz : z ∈ D) {i : FinerIdx 𝒢.step.lt_k.le} (hi : coarseSet 𝒢.S 𝒢.step.lt_k i.hat ⊆ Z) :
    (∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet 𝒢.S i.dom) μ,
        (quadPair (pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur f.U) (f.coord z))).1 μ x = (f.forms z).cfg (X.Ur f.U) μ x) ∧
      ∀ μ x, IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S i.dom) μ x →
        (quadPair (pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur f.U) (f.coord z))).2 μ x = (f.forms z).second (X.Ur f.U) μ x := by
  have hs : RetainedSmallField.fineSet 𝒢.S i.dom ⊆ RetainedSmallField.fineSet 𝒢.S (X.gs Z) := preimage_mono (CreatedInput.dom_subset hi)
  obtain ⟨h1, h2, -⟩ := f.forms_spec hz
  rw [f.pt_coord hz]
  exact ⟨fun μ x hx => h1 μ x ⟨hs hx.1, hs hx.2⟩, fun μ x hx =>
    (X.J_rep (f.rep z hz) (isInteriorBond_mono hs hx)).trans (h2 μ x (isInteriorBond_mono hs hx))⟩

/-- The rows of the form of the step are at most `B_𝔟` on every set. -/
theorem rows_norm_le (hI : I.IsReady) {q : Quad (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) N} {A : Fd N 𝒢.S n} (hn : WilsonLoop.FieldNums O q 𝒞.g A I.Bb)
    {X₁ Z₁ : Finset (scaleGrid 𝒢.S n).Idx}
    (ha : Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).ef ⁻¹' gset 𝒢.S n (X₁ ∪ Z₁)) q) :
    16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n 𝔫.mw X.hmw X.hC (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC X₁)) (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC Z₁))
        (fun _ => 1) (rowsOf (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n 𝔫.mw X.hmw X.hC (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC X₁))
          (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC Z₁)) (rowsQ 𝒢.S n 𝔫.mw X.hmw X.hC hG O.σ.cset O.σ.bset 𝔫.rM 𝒞.g q A)) ≤ c₁₂ := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hI.rows_small
  refine (retainedTripleSetLayerNorm_le _ _ _ hn.Bb_nonneg).2 fun c => ?_
  have hw : retainedAverageLayerWeight (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) (fun _ => 1) (-1) c.val = c.val.ac := by simp [retainedAverageLayerWeight]
  rw [hw]
  exact hn.data X₁ Z₁ ha c

/-- The quadruples of the family are arguments of the walks on every set of cubes in `Z`. -/
theorem admissible (I : X.CreatedInput O) (hZ : Z ⊆ X.ΛF) {z : Fin m → ℂ} (hz : z ∈ D) {Y : Finset (scaleGrid 𝒢.S n).Idx} (hY : coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z) :
    Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).ef ⁻¹' gset 𝒢.S n Y) (pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur f.U) (f.coord z)) := by
  have h1 := admissible_QXT_of_QGamXT G I.cΓ_le F.cE_le (I.adm hZ f.radii (f.rep z hz) Y hY)
  exact (congrArg (fun q : Quad (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) N => Admissible O.hD F.RW
    (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β) ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).ef ⁻¹' gset 𝒢.S n Y) q) (f.pt_coord hz)).mpr h1

/-- **The hypotheses on the terms of the operation along a family of representatives.** -/
theorem createdSetting (hI : I.IsReady) (hZ : Z ⊆ X.ΛF) (hr : I.RadiiLe f.Br f.a₀ f.a₁) {r : ℝ} (hlog : G.IsLogRadius r)
    (htA : Real.exp I.m.tA - 1 ≤ r)
    (hm : ∀ z ∈ D, ∀ i ∈ I.on Z, MovesInto hG i.dom n F.β I.m.ts ((i.1 : ℕ) < n) (3 * I.m.tJ) (X.Ur f.U) (I.𝔇 i) (f.forms z)) :
    CreatedSetting O (X.Ur f.U) f.coord 𝒞.g (I.on Z) I.f I.𝔇 (fun _ => X.Ur f.U) (fun z => formValue 𝒢.S (X.gs Z) (f.A' z)) I.α
      (fun z _ => f.forms z) I.m κ I.Bb I.η I.cζ I.ϱ Z 𝒢.bs D (5 / 3 * I.t) := by
  have hL : (0 : ℝ) < 𝒢.S.L := by exact_mod_cast 𝒢.S.Lpos
  have hts : 0 < I.m.ts := by linarith only [hI.η_pos, I.η_le]
  have hn1 := X.two_lt
  -- the numbers of the forms at the scale `n`
  have hnum : ∀ z ∈ D, ∀ i ∈ I.on Z, WilsonLoop.BaseNums G 𝒢.S i.dom n F.β (max f.a₁ f.a₀ / 𝒢.S.L) (X.Ur f.U) (f.forms z) := fun z hz i hi => by
    have h1 := (f.forms_spec hz).2.2 i.dom (CreatedInput.dom_subset (CreatedInput.mem_on.1 hi).2)
    rw [hI.βd_eq] at h1
    exact h1.finer hI.β_nonneg
  have hV : ∀ z ∈ D, ∀ μ x, X.Ur f.U μ x ∈ G.carrier := fun z hz => X.Ur_mem (f.rep z hz).rep.real_mem
  have hlie : ∀ z ∈ D, (f.forms z).IsLieC G := fun z hz => by
    have h1 := (f.forms_spec hz).2.2 _ subset_rfl
    exact ⟨h1.A_mem, h1.K_mem, h1.ψ_mem, h1.p_mem⟩
  have hskew : ∀ z ∈ D, ∀ μ ν x, (liftQ hG (f.coord z)).2.1 μ ν x = -(liftQ hG (f.coord z)).2.1 ν μ x := fun z hz μ ν x => by
    have h1 : (liftQ hG (f.coord z)).2.1 = restrK 𝒢.S (X.gs Z) (f.K z) :=
      congrArg (fun q : Quad (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) N => q.K) (f.pt_coord hz)
    rw [h1]
    exact (X.ok_rep (f.rep z hz)).2 ν μ x
  have hdata : ∀ z ∈ D, ∀ Y, coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z → ∀ A ∈ SmallFd G (S₀ 𝒢.S n 𝒢.bs Y) (5 / 3 * I.t), ∀ i ∈ I.on Z, i.hat ⊆ Y →
      WilsonLoop.FieldData O (X.Ur f.U) (liftQ hG (f.coord z)) 𝒞.g A i.hat (Y \ i.hat) := fun z hz Y hY A hA i hi hiY => by
    have ha : ∀ W ⊆ Y \ i.hat, Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
        ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).ef ⁻¹' gset 𝒢.S n (i.hat ∪ W)) (Quad.move (X.Ur f.U) (liftQ hG (f.coord z))) := fun W hW =>
      (f.admissible I hZ hz hY).mono (preimage_mono (gset_mono (Finset.union_subset hiY (hW.trans Finset.sdiff_subset))))
    refine ⟨WilsonLoop.lieCQuad_liftQ hG _, hskew z hz, ha _ subset_rfl, fun W hW => ?_, Finset.sdiff_disjoint⟩
    have h1 := rows_norm_le hI (I.nums (X.Ur f.U) (liftQ hG (f.coord z)) A hA.2.2) (ha W hW)
    have h2 := mul_nonneg (Real.exp_pos (112 * κp)).le (retainedTripleSetLayerNorm_nonneg
      (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n 𝔫.mw X.hmw X.hC (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC i.hat)) (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC W))
      (fun _ => 1) (fun _ => zero_le_one) (rowsOf _ (rowsQ 𝒢.S n 𝔫.mw X.hmw X.hC hG O.σ.cset O.σ.bset 𝔫.rM 𝒞.g
        (Quad.move (X.Ur f.U) (liftQ hG (f.coord z))) A)))
    linarith only [h1, h2]
  refine ⟨fun z hz Y hYc hY A hA => ?_, hskew, fun z hz Y hYc hY A hA i hi hiY => ?_, fun z hz i hi H hH h hh hb => ?_⟩
  · refine ⟨hI.simple, hdata z hz Y hY A hA, I.nums _ _ A hA.2.2, hI.L11, hI.β_le, hI.Lω, hV z hz, hI.α_nonneg, hI.α_le, fun i hi => ?_,
      fun i hi => hI.layer i (CreatedInput.mem_on.1 hi).1 ((CreatedInput.mem_on.1 hi).2.trans hZ), hI.good, fun i hi => ?_, hI.ϱ_nonneg, hI.η_pos,
      by linarith only [hI.η_pos, I.η_le], hI.η₀_le, hI.cζ_nonneg, hI.zeta⟩
    · -- the configuration over `U`
      have hN := hnum z hz i hi
      have hle : max f.a₁ f.a₀ / 𝒢.S.L ≤ I.α := by
        rw [div_le_iff₀ hL, mul_comm]; exact max_le hr.α₁ hr.α₀
      have hsp : ∀ y ∈ RetainedSmallField.fineSet 𝒢.S i.dom, vectorBlockSpacing (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) y ≤ sp 𝒢.S.L 𝒢.S.k n := fun y hy => by
        exact (vectorBlockSpacing_eq_sp (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) y).trans_le
          (Lattices.SeqDom.sp_mono 𝒢.S (hI.layer i (CreatedInput.mem_on.1 hi).1 ((CreatedInput.mem_on.1 hi).2.trans hZ) y hy))
      have hp0 := fun y => (vectorBlockSpacing_pos (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) y).le
      refine ⟨fun μ y h1 h2 => ?_, fun μ y h1 h2 => ?_, fun μ κ' y h1 h2 h3 h4 => ?_⟩
      · refine ((f.quad_agree hz (CreatedInput.mem_on.1 hi).2).1 μ y ⟨h1, h2⟩).trans ?_
        show expU ((Complex.I * PairConcrete.aC 𝒢.S) • (f.forms z).A μ y) * _ = _
        rw [mul_smul]
        rfl
      · exact ((mul_le_mul_of_nonneg_right (hsp y h1) (norm_nonneg _)).trans (hN.A_sup μ y ⟨h1, h2⟩)).trans hle
      · exact ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp0 y) (hsp y h1) 2) (norm_nonneg _)).trans (hN.A_grad κ' μ y ⟨h1, h2, h3, h4⟩)).trans hle
    · -- the term
      obtain ⟨h1, h2⟩ := f.quad_agree hz (CreatedInput.mem_on.1 hi).2
      have hT := (CreatedInput.mem_on.1 hi).1
      refine ⟨(I.reads i hT).1, hI.one_le i hT, (I.reads i hT).2, h1, h2,
        (hI.old i hT).pairFam X.lieC (hV z hz) (hm z hz i hi), hI.triv i hT, fun hin c hx => ?_⟩
      · have hle : 6 * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * f.Br * f.a₀ / 𝒢.S.L ≤ I.m.tA := by rw [div_le_iff₀ hL, mul_comm I.m.tA]; exact hr.tA
        have hN' : 2 * (𝒢.S.L ^ n + 2) < SequenceAverages.N0 𝒢.S := by
          have h3 : 𝒢.S.L ^ n ≤ 𝒢.S.L ^ (n + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos (Nat.le_succ n)
          omega
        have h64 : 6 * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * f.Br * f.a₀ / 𝒢.S.L ≤ 1 / 64 := hle.trans (hI.good.tA_le.trans (by norm_num))
        obtain ⟨P, -, -, hP⟩ := WilsonLoop.PairConditions.exists_spaceNumbers 𝒢.step.lt_k (f.rep z hz).rep.conditions f.radii.pos₀.le hN' hlog h64
          ((sub_le_sub_right (Real.exp_le_exp.2 hle) 1).trans htA)
        obtain ⟨v, A₁, hg⟩ := (hP i (CreatedInput.mem_on.1 hi).2).2 hin c hx
        exact ⟨v, A₁, hg.hU, hg.hv, hg.hA, hg.eq, fun μ x hx => (hg.sup μ x hx).trans hle, fun μ ν x hx => (hg.grad μ ν x hx).trans hle, hg.nonneg.trans hle,
          hI.good.tA_le.trans (by norm_num)⟩
  · exact hI.rows_holo _ (hdata z hz Y hY A hA i hi hiY) hA.2.2
  · -- the functions of the forms are holomorphic in the quadruple
    have hT := (CreatedInput.mem_on.1 hi).1
    obtain ⟨h1, h2⟩ := f.quad_agree hz (CreatedInput.mem_on.1 hi).2
    have hℓ := (liftQ hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)).analyticAt (f.coord z)
    have hw : AnalyticAt ℂ (fun p : QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) × Form1 N (SequenceAverages.N0 𝒢.S) => liftQ hG p.1) (f.coord z, H) :=
      hℓ.comp_of_eq analyticAt_fst rfl
    have hU : ∀ μ x, AnalyticAt ℂ (fun p : QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) × Form1 N (SequenceAverages.N0 𝒢.S) =>
        ((quadPair (pt hG (X.Ur f.U) p.1)).1 μ x : Matrix (Fin N) (Fin N) ℂ)) (f.coord z, H) := fun μ x => by
      have h3 := WilsonLoop.analyticAt_expMul (a := PairConcrete.aC 𝒢.S) (A := fun p : QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) ×
        Form1 N (SequenceAverages.N0 𝒢.S) => (liftQ hG p.1).1) (U := fun _ => X.Ur f.U) (e := (f.coord z, H)) (ν := μ) (x := x)
        (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_fst.comp hw) μ) x) analyticAt_const
      refine h3.congr (Eventually.of_forall fun p => ?_)
      show ((expU ((Complex.I * PairConcrete.aC 𝒢.S) • (liftQ hG p.1).1 μ x) * X.Ur f.U μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = _
      rw [mul_smul]
      rfl
    have hs : AnalyticAt ℂ (fun p : QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) × Form1 N (SequenceAverages.N0 𝒢.S) => (liftQ hG p.1).2) (f.coord z, H) :=
      analyticAt_snd.comp hw
    have hJ : ∀ μ x, AnalyticAt ℂ (fun p : QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) × Form1 N (SequenceAverages.N0 𝒢.S) =>
        (quadPair (pt hG (X.Ur f.U) p.1)).2 μ x) (f.coord z, H) := fun μ x => by
      have k1 := WilsonLoop.analyticAt_Ds2 (a := PairConcrete.aC 𝒢.S) (K := fun p : QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) ×
        Form1 N (SequenceAverages.N0 𝒢.S) => (liftQ hG p.1).2.1) hU (fun μ ν x => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1
          (analyticAt_fst.comp hs) μ) ν) x) μ x
      have k2 := WilsonLoop.analyticAt_D0 (a := PairConcrete.aC 𝒢.S) (ψ := fun p : QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) ×
        Form1 N (SequenceAverages.N0 𝒢.S) => (liftQ hG p.1).2.2.1) (hU μ x) (fun x => analyticAt_pi_iff.1 (analyticAt_fst.comp (analyticAt_snd.comp hs)) x)
      exact (k1.add k2).add (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_snd.comp (analyticAt_snd.comp hs)) μ) x)
    have hfd := finiteDimensional_coord hG (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) 𝒢.S
    refine (hI.old i hT).analyticAt_pairMove (q := fun p : QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) × Form1 N (SequenceAverages.N0 𝒢.S) =>
      quadPair (pt hG (X.Ur f.U) p.1)) (H := fun p => WilsonLoop.projF hG 𝒢.S p.2) hU hJ
      (fun μ x => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (((WilsonLoop.projF hG 𝒢.S).analyticAt _).comp analyticAt_snd) μ) x)
      (Eventually.of_forall fun p μ x => ?_) (fun p ν x => (JacZ.projC hG (p.2 ν x)).2) ?_
    · obtain ⟨g1, g2, g3, g4⟩ := WilsonLoop.lieCQuad_liftQ hG p.1
      have hc : ∀ μ x, (quadPair (pt hG (X.Ur f.U) p.1)).1 μ x ∈ G.complexified := fun μ x => by
        have h4 := expMul_mem (PairConcrete.aC 𝒢.S) hG (fun μ x => X.lieC (hV z hz μ x)) g1 μ x
        have e : (quadPair (pt hG (X.Ur f.U) p.1)).1 μ x = expMul (PairConcrete.aC 𝒢.S) (liftQ hG p.1).1 (X.Ur f.U) μ x := by
          show _ = expU ((Complex.I * PairConcrete.aC 𝒢.S) • (liftQ hG p.1).1 μ x) * X.Ur f.U μ x
          rw [mul_smul]
          rfl
        rw [e]; exact h4
      exact ⟨hc μ x, (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (Ds2_mem (PairConcrete.aC 𝒢.S) hG hc g2 μ x)
        (PairTerms.D0_mem_at hG (PairConcrete.aC 𝒢.S) hc (g3 _) (g3 _))) (g4 μ x)⟩
    · show pairMove hG _ (WilsonLoop.projF hG 𝒢.S H) ∈ I.𝔇 i
      rw [WilsonLoop.projF_of_mem hH]
      obtain ⟨k1, k2⟩ := WilsonLoop.pairMove_agree (hG := hG) (S := 𝒢.S) (X := i.dom)
        (q := quadPair (pt (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG (X.Ur f.U) (f.coord z)))
        (q' := ((f.forms z).cfg (X.Ur f.U), (f.forms z).second (X.Ur f.U))) h1 h2 H
      refine ((hI.old i hT).congr _ _ k1 k2).2 ?_
      exact (hm z hz i hi).mem hH (hb.mono_h hh.le)

/-- **The family as a family at which the new term is formed**, if the forms over the real pairs of the family are real. -/
def createdFam (hI : I.IsReady) (hZ : Z ⊆ X.ΛF) (hr : I.RadiiLe f.Br f.a₀ f.a₁) {r : ℝ} (hlog : G.IsLogRadius r) (htA : Real.exp I.m.tA - 1 ≤ r)
    (hm : ∀ z ∈ D, ∀ i ∈ I.on Z, MovesInto hG i.dom n F.β I.m.ts ((i.1 : ℕ) < n) (3 * I.m.tJ) (X.Ur f.U) (I.𝔇 i) (f.forms z))
    (hreal : ∀ z ∈ D, 𝒢.PairReal (f.q z) → (f.forms z).IsReal G) : CreatedFam I Z m D where
  toRepFam := f
  V := fun _ => X.Ur f.U
  B₁ := fun z => formValue 𝒢.S (X.gs Z) (f.A' z)
  P := fun z _ => f.forms z
  setting := f.createdSetting hI hZ hr hlog htA hm
  rows_le := fun z hz Y _ hY A hA i _ hiY => rows_norm_le hI (I.nums (X.Ur f.U) (liftQ hG (f.coord z)) A hA.2.2)
    ((f.admissible I hZ hz hY).mono (preimage_mono (gset_mono (Finset.union_subset hiY Finset.sdiff_subset))))
  real := fun z hz hq _ _ => hreal z hz hq
  moved := fun z hz i hi H hH h hh hb => (hm z hz i hi).mem hH (hb.mono_h hh.le)

end RepFam

end FluctStep

end WalkFamilies
end CoreLean

end
