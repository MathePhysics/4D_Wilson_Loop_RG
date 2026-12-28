module

public import CoreLean.ParamCanonical
public import CoreLean.ParamLocG
public import CoreLean.ParamLocL

@[expose] public section

/-!
# `prop:parameter-field`(iv): the quadratic rows and the canonical linearising step

The rows of the quadratic average `𝖢^{(2)}(Y, Y)` at the rows of `C` agree for configurations which agree on `C` and
arguments with equal `C`-parts (`quadRows_rowP_congr`), and its other rows read the rest of the argument
(`quadRows_rowQ_congr`). The canonical linearising step composed with the compression is holomorphic on the open ball
of its radius (`dcan_analyticAt`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds SFLocality BlockFormDirichlet BlockFormDirichlet.LayerBump
  RetainedVariational MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

/-- **The rows of `𝖢^{(2)}(Y, Y)` in `C`** agree for configurations which agree on `C` and equal `C`-parts. -/
theorem quadRows_rowP_congr {Z C : Set Torus} (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hcubeP : ∀ b : retainedTripleSetRows Z, b.val.val.2.1 ∈ C → ∀ z : Fine, S.ef z ∈ retainedTripleSetCube b.val.val.2.1 → S.ef z ∈ C)
    (V V' : Cfg) (hV : ∀ i x, S.ef x ∈ C → S.ef (x + unit _ i) ∈ C → V' i x = V i x)
    (h2' : ∀ b : retainedTripleSetRows Z, ContDiffAt ℂ 2 (remMap S (fun _ => True) logUnit V' b.val) 0)
    (Y Y' : Forms) (hYY : WalkFamilies.formP C Y = WalkFamilies.formP C Y') :
    WalkFamilies.rowP Z C (retainedTripleSetQuadratic Z V Y Y) =
      WalkFamilies.rowP Z C (retainedTripleSetQuadratic Z V' Y' Y') := by
  funext b
  by_cases hb : b.val.val.2.1 ∈ C
  · simp only [WalkFamilies.rowP, hb, ite_true]
    have hsupp : ∀ e ∈ layerAverageSupport S b.val, Y e.2 e.1 = Y' e.2 e.1 := fun e he => by
      have hC := hcubeP b hb e.1 (support_mem_cube hRM b he)
      have := congrFun (congrFun hYY e.2) e.1
      simpa only [WalkFamilies.formP, hC, ite_true] using this
    show C2 S (fun _ => True) logUnit V Y Y b.val = C2 S (fun _ => True) logUnit V' Y' Y' b.val
    rw [C2_row_congr_config hn hRM V V' b fun i y hy => (hV i y (hcubeP b hb y hy.1) (hcubeP b hb _ hy.2)).symm]
    exact C2_congr_support S V' b.val hn (h2' b) Y Y Y' Y' hsupp hsupp
  · simp only [WalkFamilies.rowP, hb, ite_false]

/-- **The other rows of `𝖢^{(2)}(Y, Y)`** read the rest of the argument. -/
theorem quadRows_rowQ_congr {Z C : Set Torus} (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hcubeQ : ∀ b : retainedTripleSetRows Z, b.val.val.2.1 ∉ C → ∀ z : Fine, S.ef z ∈ retainedTripleSetCube b.val.val.2.1 → S.ef z ∉ C)
    (V : Cfg) (h2 : ∀ b : retainedTripleSetRows Z, ContDiffAt ℂ 2 (remMap S (fun _ => True) logUnit V b.val) 0)
    (Y₁ Y₀ : Forms) (hQ : WalkFamilies.formQ C Y₁ = WalkFamilies.formQ C Y₀) :
    WalkFamilies.rowQ Z C (retainedTripleSetQuadratic Z V Y₁ Y₁) =
      WalkFamilies.rowQ Z C (retainedTripleSetQuadratic Z V Y₀ Y₀) := by
  funext b
  by_cases hb : b.val.val.2.1 ∈ C
  · simp only [WalkFamilies.rowQ, hb, ite_true]
  · simp only [WalkFamilies.rowQ, hb, ite_false]
    have hsupp : ∀ e ∈ layerAverageSupport S b.val, Y₁ e.2 e.1 = Y₀ e.2 e.1 := fun e he => by
      have hC : S.ef e.1 ∉ C := hcubeQ b hb e.1 (support_mem_cube hRM b he)
      have := congrFun (congrFun hQ e.2) e.1
      simpa only [WalkFamilies.formQ, hC, ite_false] using this
    exact C2_congr_support S V b.val hn (h2 b) Y₁ Y₁ Y₀ Y₀ hsupp hsupp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {G : GaugeGroup N} {hG : G.LieInput}
  {Z : Set (Tor (ellT S.L S.mT))} {q₀ : E} {V : E → Config N (SequenceAverages.N0 S)}
  {s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {op : E → RetainedTripleSetOperators hG Z} {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)}

/-- **The canonical linearising step composed with the compression is holomorphic** on the open ball. -/
theorem dcan_analyticAt (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    {X₀ : Forms} (hX : landauValueNorm (fun _ => 1) (-1) (retainedTripleCompress hG Z X₀).val <
      retainedLinearisingRadius S.L c₄ κ κ' B) :
    AnalyticAt ℂ (fun X => tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
      (retainedTripleCompress hG Z X)) X₀ := by
  have hFP' := hFP
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP'
  have hD := (hFP'.1 (retainedTripleCompress hG Z X₀) hX.le).1
  have hΨ : AnalyticAt ℂ (fun X : Forms => (q₀, retainedTripleCompress hG Z X)) X₀ :=
    analyticAt_const.prod ((retainedTripleCompress hG Z).toContinuousLinearMap.analyticAt X₀)
  have hc : AnalyticAt ℂ (fun X : Forms => D (q₀, retainedTripleCompress hG Z X)) X₀ :=
    hD.comp_of_eq (f := fun X : Forms => (q₀, retainedTripleCompress hG Z X)) hΨ rfl
  exact hc.congr (tripleDcan_germ_base hFP hX)

end CoreLean.WalkLocal
