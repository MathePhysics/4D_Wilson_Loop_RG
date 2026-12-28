module

public import CoreLean.RemVQuadDef
public import CoreLean.RemVCongr

@[expose] public section

/-! # The local terms read `A` on the bonds of `𝖻'^*` only

`lem:remainder-local`(ii), the support statement: "`𝔟` and `B` vanish at the bonds at a distance of more than `2La_n`
from `Λ`". In the coordinates, `B̃` enters `C` and hence `B' = CB̃ − hD̃(CB̃)` through its restriction to `𝖻'^*` only
(`CmapW_restrictStar`, `BprimeW_restrictStar`), so the data, the cube functions, the gauge-fixing and the Jacobian terms
at `A` and at `A|_{𝖻'^*}` agree (`rowsQ_restrictStar`, `cubeFQ_restrictStar`, `gaugeYW_restrictStar`,
`jacRW_restrictStar`); `𝐕_J(Y)` is the same at both (`VJQ_restrictStar`), and `𝐕_g(Y)` is where its terms are twice
differentiable at `0` (`Vg_restrict`, from `T2_congr_proj` with the projection `B̃ ↦ B̃|_{𝖻'^*}`).
* `restrictStarW_idem`, `CmapW_restrictStar`, `BprimeW_restrictStar`, `Vg_restrict`, `rowsQ_restrictStar`,
  `cubeFQ_restrictStar`, `gaugeYW_restrictStar`, `jacRW_restrictStar`, `VJQ_restrictStar`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean

namespace RemainderLocal

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
variable {α κ π : Type*} [DecidableEq α]

/-- **`𝐕_g(Y)` reads `A` through an idempotent projection `R`** if its terms do and are twice differentiable at `0`. -/
theorem Vg_restrict (R : (ι → F) →L[ℂ] (ι → F)) (hR : R.comp R = R) (g : ℂ) (K : Finset κ) (Yc : κ → Finset α)
    (t : κ → Finset α → (ι → F) → ℂ) (Py : Finset π) (Yy : π → Finset α) (Gy : π → (ι → F) → ℂ) (Y : Finset α)
    (A : ι → F) (ht : ∀ k ∈ K.filter (fun k => Yc k ⊆ Y), ContDiffAt ℂ 2 (t k (Y \ Yc k)) 0 ∧
      ∀ A₁ A₂, R A₁ = R A₂ → t k (Y \ Yc k) A₁ = t k (Y \ Yc k) A₂)
    (hG : ∀ y ∈ Py.filter (fun y => Yy y = Y), ContDiffAt ℂ 2 (Gy y) 0 ∧ ∀ A₁ A₂, R A₁ = R A₂ → Gy y A₁ = Gy y A₂) :
    Vg g K Yc t Py Yy Gy Y A = Vg g K Yc t Py Yy Gy Y (R A) := by
  have hRR : R (R A) = R A := by
    have := congrArg (fun L : (ι → F) →L[ℂ] (ι → F) => L A) hR
    simpa using this
  unfold Vg
  congr 2
  · refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hd, he⟩ := ht k hk
    rw [he A (R A) hRR.symm, T2_congr_proj R hR hd Filter.univ_mem (fun _ _ => trivial)
      (fun A₁ _ A₂ _ h => he A₁ A₂ h) (A₁ := A) (A₂ := R A) hRR.symm]
  · refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨hd, he⟩ := hG y hy
    rw [he A (R A) hRR.symm, T2_congr_proj R hR hd Filter.univ_mem (fun _ _ => trivial)
      (fun A₁ _ A₂ _ h => he A₁ A₂ h) (A₁ := A) (A₂ := R A) hRR.symm]

end RemainderLocal

namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Frame

variable {h m k j : ℕ}

omit [NeZero N] in
/-- The restriction to `𝖻'^*` is idempotent. -/
lemma restrictStarW_idem (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (B : Form1 N (nn h m k j)) : restrictStarW cset bset (restrictStarW cset bset B) = restrictStarW cset bset B := by
  funext ν z
  simp only [restrictStarW]
  split_ifs <;> rfl

omit [NeZero N] in
/-- The restriction to `𝖻'^*` as a continuous linear map is idempotent. -/
lemma restrictStarL_idem (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j)) :
    (restrictStarL (N := N) cset bset).comp (restrictStarL cset bset) = restrictStarL cset bset :=
  ContinuousLinearMap.ext fun B => restrictStarW_idem cset bset B

omit [NeZero N] in
/-- **`C` reads `B̃` on `𝖻'^*` only.** -/
lemma CmapW_restrictStar (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (W : Config N (nn h m k j)) (B : Form1 N (nn h m k j)) :
    CmapW cset bset W (restrictStarW cset bset B) = CmapW cset bset W B := by
  simp only [CmapW, restrictStarW_idem]

omit [NeZero N] in
/-- **`B'` reads `B̃` on `𝖻'^*` only.** -/
lemma BprimeW_restrictStar (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j))
    (rM : ℝ) (W : Config N (nn h m k j)) (B : Form1 N (nn h m k j)) :
    BprimeW cset bset rM W (restrictStarW cset bset B) = BprimeW cset bset rM W B := by
  simp only [BprimeW, CmapW_restrictStar]

omit [NeZero N] in
/-- `(cB̃)|_{𝖻'^*} = c·B̃|_{𝖻'^*}`. -/
lemma restrictStarW_smul (cset : Finset (Fin 4 × CoarseL h m k j)) (bset : Finset (Fin 4 × FineL h m k j)) (a : ℂ)
    (B : Form1 N (nn h m k j)) : restrictStarW cset bset (a • B) = a • restrictStarW cset bset B :=
  (restrictStarL cset bset).map_smul a B

end Frame

section Quad

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The data read `A` on `𝖻'^*` only.** -/
lemma rowsQ_restrictStar (hG : G.LieInput) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM g : ℝ) (Φ : Quad (TT) N)
    {A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n)} (hA : restrictStarW cset bset A₁ = restrictStarW cset bset A₂) :
    rowsQ S n mw hmw' hC hG cset bset rM g Φ A₁ = rowsQ S n mw hmw' hC hG cset bset rM g Φ A₂ := by
  have e : BprimeW cset bset rM (Vq (hS S) S.mT S.k Φ.U n) ((g : ℂ) • A₁) =
      BprimeW cset bset rM (Vq (hS S) S.mT S.k Φ.U n) ((g : ℂ) • A₂) := by
    rw [← BprimeW_restrictStar, restrictStarW_smul, hA, ← restrictStarW_smul, BprimeW_restrictStar]
  simp only [rowsQ, e]

/-- **The cube functions read `A` on `𝖻'^*` only.** -/
lemma cubeFQ_restrictStar {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (σ' : Finset (stepSigma0 S n mw hmw' hC hmn k))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (TT) N) {A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n)}
    (hA : restrictStarW cset bset A₁ = restrictStarW cset bset A₂) :
    cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ A₁ =
      cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ A₂ := by
  unfold cubeFQ
  rw [rowsQ_restrictStar S n mw hmw' hC hG cset bset rM g Φ hA]

omit [NeZero N] in
/-- **The gauge-fixing terms read `A` on `𝖻'^*` only.** -/
lemma gaugeYW_restrictStar (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM : ℝ) (W : Config N (nn (hS S) S.mT S.k n)) (g : ℝ)
    (y : Site (nn (hS S) S.mT S.k (n + 1))) {A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n)}
    (hA : restrictStarW cset bset A₁ = restrictStarW cset bset A₂) :
    gaugeYW S n cset bset rM W g y A₁ = gaugeYW S n cset bset rM W g y A₂ := by
  unfold gaugeYW
  rw [← BprimeW_restrictStar, restrictStarW_smul, hA, ← restrictStarW_smul, BprimeW_restrictStar]

omit [NeZero N] in
/-- **The Jacobian terms read `A` on `𝖻'^*` only.** -/
lemma jacRW_restrictStar (hG : G.LieInput) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM : ℝ) (W : Config N (nn (hS S) S.mT S.k n)) (g : ℝ)
    (r : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n))
    {A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n)} (hA : restrictStarW cset bset A₁ = restrictStarW cset bset A₂) :
    jacRW hG cset bset rM W g r A₁ = jacRW hG cset bset rM W g r A₂ := by
  rcases r with c | b
  · show JcW hG cset rM W (CmapW cset bset W ((g : ℂ) • A₁)) c = JcW hG cset rM W (CmapW cset bset W ((g : ℂ) • A₂)) c
    rw [← CmapW_restrictStar, restrictStarW_smul, hA, ← restrictStarW_smul, CmapW_restrictStar]
  · show Complex.log (detC hG (BprimeW cset bset rM W ((g : ℂ) • A₁) b.1 b.2)) =
      Complex.log (detC hG (BprimeW cset bset rM W ((g : ℂ) • A₂) b.1 b.2))
    rw [← BprimeW_restrictStar, restrictStarW_smul, hA, ← restrictStarW_smul, BprimeW_restrictStar]

/-- **`𝐕_J(Y)` reads `A` on `𝖻'^*` only.** -/
lemma VJQ_restrictStar (hG : G.LieInput) (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
    (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)) (rM g : ℝ)
    (Yr : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n) →
      Finset (Tor (ellT (TT).L (TT).mT)))
    (Φ : Quad (TT) N) (Y : Finset (Tor (ellT (TT).L (TT).mT))) {A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n)}
    (hA : restrictStarW cset bset A₁ = restrictStarW cset bset A₂) :
    VJQ S n mw hmw' hC hG cset bset rM g Yr Φ Y A₁ = VJQ S n mw hmw' hC hG cset bset rM g Yr Φ Y A₂ := by
  unfold VJQ VJ
  exact Finset.sum_congr rfl fun r _ => jacRW_restrictStar S n hG cset bset rM _ g r hA

end Quad

end RetainedUnit
end CoreLean
