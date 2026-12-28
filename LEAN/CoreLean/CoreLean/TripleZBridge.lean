module

public import CoreLean.DeltaTwoDomain
public import CoreLean.OldTerms
public import CoreLean.ParamFieldT
public import CoreLean.ParamLocF
public import CoreLean.ParamMonoC

@[expose] public section

/-! # `lem:remainder-local`(i), RL3-3: the function of a triple on a set with all rows is the critical solution

The proof of `lem:remainder-local`(i): "at `s = (1, …, 1)` the operators with parameters are these operators and
`ℋ_n((1, …, 1); 𝔟) = ℋ_n(𝔟)`", and then `prop:action-fluctuation` is applied to `ℋ_n(𝔟)`; the definition of triples
(`def:operator-triple`, after it): "Its functions with the source `𝔣 = G̃𝐉` are those of that proposition, and `Φ` is
the map `Φ₀`".

The function of `prop:parameter-field` is that of a triple on the set `Z(σ)` (`tripleSolCan`, rows `retainedTripleSetRows
Z`), and `thm:critical` is formed on a wide Dirichlet domain `Ω` (rows `retainedLayerBonds S Ω`,
`retainedCriticalSolution`). Here `Z` is a set which contains the fine sites of `Ω` and the first ends of its layer bonds
(as `Z(σ₀)` does, `ParamZUniv`), and `rowsTo` restricts the rows of `Z` to the layer bonds of `Ω`. The operators of the
triple are those of `thm:critical` (`H = H_π`, `H₀ = dirichletH0`, `G̃` the projected second Green operator), which read
their data at the layer bonds of `Ω` only, and the source is the current. The linearising step of the triple, restricted to
the layer bonds of `Ω`, solves the linearising equation of the chart: the remainder at a layer bond of `Ω` reads the field
at the bonds of `Ω` only. It is the only solution in the ball: a row of `Z` which is not a layer bond of `Ω` has the scale
`0`, where the remainder vanishes, so that a solution of the chart's equation, extended by `0`, solves that of the triple
(`zbridge_linearising`). Hence the triple's quadratic operator and gradient are the chart's on the forms of `Ω`, the fixed
point of the triple is a fixed point of the chart's map `Φ₀`, and
`retained_background_triple_solution_eq_of_small_triple` gives `tripleSolCan_eq_critical`. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  RetainedGauge WalkLocal PairConcrete SFBounds BlockFormDirichlet BlockFormDirichlet.LayerBump SmallFieldBlocks Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
variable {Ω : Set (Tor (ellT S.L S.mT))}
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "n[" U "," A "]" => landauFieldNorm U (fun _ => 1) A
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms

section RowMaps

variable {Z : Set (Tor (ellT S.L S.mT))} (hRows : ∀ c ∈ retainedLayerBonds S Ω, c.1.2.1 ∈ Z)

/-- The rows of `Z` restricted to the layer bonds of `Ω`. -/
def rowsTo (ν : (retainedTripleSetRows (S := S) Z → Mat)) : Rows := fun c => ν ⟨c.val, hRows c.val c.prop⟩

omit [NeZero N] in
theorem rowsTo_sub (ν μ : (retainedTripleSetRows (S := S) Z → Mat)) : rowsTo hRows (ν - μ) = rowsTo hRows ν - rowsTo hRows μ := rfl

theorem rowsTo_piFun (hG : G.LieInput) (ν : (retainedTripleSetRows (S := S) Z → Mat)) :
    rowsTo hRows (piFun hG (retainedTripleSetRows Z) ν) = piFun hG (retainedLayerBonds S Ω) (rowsTo hRows ν) := rfl

omit [NeZero N] in
theorem layerNorm_rowsTo_le (ν : (retainedTripleSetRows (S := S) Z → Mat)) :
    retainedLinearisingLayerNorm Ω (fun _ => 1) (rowsTo hRows ν) ≤ retainedTripleSetLayerNorm Z (fun _ => 1) ν := by
  refine Real.sSup_le (fun t ⟨c, hc⟩ => ?_) (Real.sSup_nonneg fun t ⟨c, hc⟩ => ?_)
  · rw [← hc]
    exact le_csSup ((Set.finite_range fun c : retainedTripleSetRows (S := S) Z =>
      retainedAverageLayerWeight S (fun _ => 1) (-1) c.val * ‖ν c‖).subset (by
        rintro _ ⟨c, rfl⟩; exact ⟨c, rfl⟩)).bddAbove ⟨⟨c.val, hRows c.val c.prop⟩, rfl⟩
  · rw [hc]
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg c.val.ac_pos.le _)) (norm_nonneg _)

theorem remainder_rowsTo (V : Cfg) (X : Forms) :
    rowsTo hRows (retainedTripleSetRemainder Z V X) = retainedConstraintRemainder Ω V X := rfl

theorem quadratic_rowsTo (V : Cfg) (X : Forms) :
    rowsTo hRows (retainedTripleSetQuadratic Z V X X) = retainedConstraintQuadratic Ω V X X := rfl

omit [NeZero N] in
/-- The ends of a layer bond of `Ω` are fine sites of `Ω`. -/
theorem retained_mem_image (c : LBond S) (hc : c ∈ retainedLayerBonds S Ω) :
    c ∈ retainedLayerBonds S (S.ef '' (S.ef ⁻¹' Ω)) := by
  have hx : S.ef (initialFine S c) = c.1.2.1 := ef_initialFine S c
  have hz : S.ef (ynext S c.scale (initialFine S c) c.1.2.2) = S.bend c.scale c.1.2.1 c.1.2.2 := by
    rw [ef_ynext, hx]; rfl
  exact ⟨⟨_, show S.ef _ ∈ Ω by rw [hx]; exact hc.1, hx⟩, ⟨_, show S.ef _ ∈ Ω by rw [hz]; exact hc.2, hz⟩⟩

include hRows in
/-- **The remainder at the layer bonds of `Ω` reads the field at the bonds of `Ω` only.** -/
theorem remainder_congr_domain (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (V : Cfg) {Y Y' : Forms}
    (hY : ∀ i, ∀ x ∈ bondsOf (S.ef ⁻¹' Ω) i, Y i x = Y' i x) :
    retainedConstraintRemainder Ω V Y = retainedConstraintRemainder Ω V Y' := by
  funext c
  exact remainder_row_congr (Z := Z) hn hRM V V ⟨c.val, hRows c.val c.prop⟩ (fun _ _ _ => rfl) Y Y'
    fun e he => hY e.2 e.1 (WalkFamilies.row_mem_bondsOf hWide hRM (retained_mem_image c.val c.prop) he)

end RowMaps

/-- `H_π` reads its data through the projection to `𝔤^c` only. -/
theorem Hpi_piFun (hG : G.LieInput) (U : Cfg) (J : Forms) (ν : Rows) :
    retainedLinearisingHpi hG Ω U J (piFun hG (retainedLayerBonds S Ω) ν) = retainedLinearisingHpi hG Ω U J ν := by
  have h1 := retained_background_triple_H hG Ω U J (piFun hG (retainedLayerBonds S Ω) ν)
  have h2 := congrArg (fun H : Rows →ₗ[ℂ] Forms => H ν) (retained_background_triple_lift hG Ω U J)
  exact h1.symm.trans h2

section Bridge

variable {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))} (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
  (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hZ : S.ef ⁻¹' Ω ⊆ S.ef ⁻¹' Z)
  (hRows : ∀ c ∈ retainedLayerBonds S Ω, c.1.2.1 ∈ Z)

omit [NeZero N] in
/-- An element of the space of `Z` is its own compression. -/
theorem compress_self (X : retainedTripleFineSpace hG Z) : retainedTripleCompress hG Z X.val = X := by
  apply Subtype.ext
  obtain ⟨Y, hY⟩ := X.property
  show piF1 hG (S.ef ⁻¹' Z) X.val = X.val
  rw [← hY, piF1_idem]

/-- The compression to `Z` of a form with values in `𝔤^c` is the form at the bonds of `Z`, hence of `Ω`. -/
theorem compress_apply (hZ : S.ef ⁻¹' Ω ⊆ S.ef ⁻¹' Z) (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC) (i : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (S.ef ⁻¹' Ω) i) :
    (retainedTripleCompress hG Z A).val i x = A i x := by
  have hx' : x ∈ bondsOf (S.ef ⁻¹' Z) i := ⟨hZ hx.1, hZ hx.2⟩
  show (bondsOf (S.ef ⁻¹' Z) i).indicator (fun y => piProj hG (A i y)) x = A i x
  rw [Set.indicator_of_mem hx']
  exact RelativeAverage.piProj_self hG (hA i x)

/-- The compression does not increase the value norm of a form with values in `𝔤^c`. -/
theorem compress_norm_le (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC) :
    landauValueNorm (fun _ => 1) (-1) (retainedTripleCompress hG Z A).val ≤ landauValueNorm (fun _ => 1) (-1) A := by
  refine landauValueNorm_le _ _ _ fun i x => ?_
  refine le_trans ?_ (landauValue_sample_le (fun _ => 1) (-1) A i x)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_one (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _))
  show ‖(bondsOf (S.ef ⁻¹' Z) i).indicator (fun y => piProj hG (A i y)) x‖ ≤ ‖A i x‖
  by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Z) i
  · rw [Set.indicator_of_mem hx, RelativeAverage.piProj_self hG (hA i x)]
  · rw [Set.indicator_of_notMem hx, norm_zero]; exact norm_nonneg _

variable {U : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)} {op : RetainedTripleSetOperators hG Z}
  (hH : ∀ ν : (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ), (op.H ν).val = retainedLinearisingHpi hG Ω U J (rowsTo hRows ν))

include hH in
/-- The lift of the triple is `H_π` after the rows. -/
theorem setLift_apply (ν : (retainedTripleSetRows (S := S) Z → Mat)) :
    retainedTripleSetLift hG Z op ν = retainedLinearisingHpi hG Ω U J (rowsTo hRows ν) := by
  show (op.H (piFun hG (retainedTripleSetRows Z) ν)).val = _
  rw [hH, rowsTo_piFun, Hpi_piFun]

include hH in
/-- The quadratic operator of the triple is that of the background triple. -/
theorem setQuadOp_eq :
    retainedTripleSetQuadraticOperator hG Z U J op =
      retainedTripleQuadraticOperator hG Ω U J (retainedBackgroundTripleOperators hG Ω U J) := by
  have hL : retainedTripleSetLift hG Z op ∘ₗ (LinearMap.pi fun c : retainedTripleSetRows Z => LinearMap.proj c.val) =
      retainedTripleLift hG Ω (retainedBackgroundTripleOperators hG Ω U J) ∘ₗ retainedLayerRestrictL Ω := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, setLift_apply hRows hH, retained_background_triple_lift]
    rfl
  dsimp only [retainedTripleSetQuadraticOperator, retainedTripleQuadraticOperator]
  rw [hL]

/-- The linearising step of the triple, read on the bonds of the layers. -/
def zbridgeD (hG : G.LieInput) (Z : Set Torus) (hRows : ∀ c ∈ retainedLayerBonds S Ω, c.1.2.1 ∈ Z) (U : Cfg)
    (op : RetainedTripleSetOperators hG Z) (a₃ : ℝ) (A : Forms) : Rows :=
  rowsTo hRows (tripleDcan hG Z U op a₃ (retainedTripleCompress hG Z A))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q₀ : E} {V : E → Config N (SequenceAverages.N0 S)} {s : E → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {opF : E → RetainedTripleSetOperators hG Z} {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ)}

include hWide hRM hn hZ in
/-- **The linearising step of the triple solves the linearising equation of the chart**, with the bound and the
uniqueness in the ball of the radius `a₃` of the triple. -/
theorem zbridge_linearising (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s opF β B θ γ c₄ κ κ' a₅ C₇ D)
    (hH : ∀ ν : (retainedTripleSetRows (S := S) Z → Mat), ((opF q₀).H ν).val =
      retainedLinearisingHpi hG Ω (V q₀) (current (aC S) hG (V q₀)) (rowsTo hRows ν))
    (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC)
    (hAn : landauValueNorm (fun _ => 1) (-1) A ≤ retainedLinearisingRadius S.L c₄ κ κ' B) :
    let D₂ := zbridgeD hG Z hRows (V q₀) (opF q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
    retainedLinearisingLayerNorm Ω (fun _ => 1) (D₂ A) ≤ retainedLinearisingRadius S.L c₄ κ κ' B ∧
      D₂ A = retainedConstraintRemainder Ω (V q₀)
        (A - retainedLinearisingHpi hG Ω (V q₀) (current (aC S) hG (V q₀)) (D₂ A)) ∧
      (∀ c, D₂ A c ∈ G.lieC) ∧
      ∀ ν : Rows, (∀ c, ν c ∈ G.lieC) → retainedLinearisingLayerNorm Ω (fun _ => 1) ν ≤
        retainedLinearisingRadius S.L c₄ κ κ' B →
        ν = retainedConstraintRemainder Ω (V q₀)
          (A - retainedLinearisingHpi hG Ω (V q₀) (current (aC S) hG (V q₀)) ν) → ν = D₂ A := by
  intro D₂
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  set Az := retainedTripleCompress hG Z A
  have hAzn : landauValueNorm (fun _ => 1) (-1) Az.val ≤ a₃ := (compress_norm_le A hA).trans hAn
  -- the remainder does not see the difference of `A` and its compression
  have hcut : ∀ X : Forms, retainedConstraintRemainder Ω (V q₀) (Az.val - X) =
      retainedConstraintRemainder Ω (V q₀) (A - X) := fun X =>
    remainder_congr_domain hRows hWide hRM hn (V q₀) fun i x hx => by
      show Az.val i x - X i x = A i x - X i x
      rw [compress_apply hZ A hA i x hx]
  have hFP' := hFP
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP'
  obtain ⟨hcl, -⟩ := hFP'
  obtain ⟨-, hEq, hLie, hb, hUni⟩ := hcl Az hAzn
  have hDc : tripleDcan hG Z (V q₀) (opF q₀) a₃ Az = D (q₀, Az) := tripleDcan_eq_base hFP hAzn
  have hD2 : D₂ A = rowsTo hRows (D (q₀, Az)) := by
    show rowsTo hRows (tripleDcan hG Z (V q₀) (opF q₀) a₃ Az) = _
    rw [hDc]
  have he : D (q₀, Az) = retainedTripleSetRemainder Z (V q₀) (Az - (opF q₀).H (D (q₀, Az))).val :=
    hEq.self_of_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hD2]
    exact (layerNorm_rowsTo_le hRows _).trans hb
  · rw [hD2]
    conv_lhs => rw [he]
    rw [remainder_rowsTo, Submodule.coe_sub, hcut, hH]
  · rw [hD2]
    exact fun c => hLie _
  · classical
    intro ν hν hνn hνe
    -- the extension of `ν` by `0` solves the equation of the triple
    set μ : (retainedTripleSetRows (S := S) Z → Mat) := fun c =>
      if h : c.val ∈ retainedLayerBonds S Ω then ν ⟨c.val, h⟩ else 0 with hμ
    have hμν : rowsTo hRows μ = ν := funext fun c => dite_eq_left c.prop
    have hμL : ∀ c, μ c ∈ G.lieC := fun c => by
      simp only [hμ]
      split_ifs with h
      · exact hν _
      · exact (G.lieCSubmodule hG).zero_mem
    have ha₃ : 0 ≤ a₃ := (landauValueNorm_nonneg _ (fun _ => zero_le_one) _ _).trans hAn
    have hμn : retainedTripleSetLayerNorm Z (fun _ => 1) μ ≤ a₃ := by
      refine (retainedTripleSetLayerNorm_le Z (fun _ => 1) _ ha₃).2 fun c => ?_
      simp only [hμ]
      split_ifs with h
      · exact ((retainedLinearisingLayerNorm_le Ω (fun _ => 1) ν ha₃).1 hνn) ⟨c.val, h⟩
      · rw [norm_zero, mul_zero]; exact ha₃
    have hμe : μ = retainedTripleSetRemainder Z (V q₀) (Az - (opF q₀).H μ).val := by
      funext c
      by_cases h : c.val ∈ retainedLayerBonds S Ω
      · have h1 : μ c = ν ⟨c.val, h⟩ := dite_eq_left h
        have h2 : ν = rowsTo hRows (retainedTripleSetRemainder Z (V q₀) (Az - (opF q₀).H μ).val) := by
          rw [remainder_rowsTo, Submodule.coe_sub, hcut, hH, hμν]
          exact hνe
        rw [h1]
        exact congrFun h2 ⟨c.val, h⟩
      · have h1 : μ c = 0 := dite_eq_right h
        have h0 : c.val.scale = 0 := by
          by_contra hs
          exact h (retained_of_scale_pos S Ω hRM (retained_nested_wide_margin Ω hWide) c.val (Nat.pos_of_ne_zero hs))
        rw [h1]
        show (0 : Mat) = (c.val.ac : ℂ)⁻¹ • RemainderLink.Cseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) (V q₀) c.val _
        rw [constraintRemainder_row_zero_scale (V q₀) c.val _ h0, smul_zero]
    rw [hD2, ← hUni μ hμL hμn hμe, hμν]


include hWide hRM hn hZ in
/-- **Near a small form with values in `𝔤^c` the linearising step of the triple is the chart's.** -/
theorem zbridge_near (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s opF β B θ γ c₄ κ κ' a₅ C₇ D)
    (hH : ∀ ν : (retainedTripleSetRows (S := S) Z → Mat), ((opF q₀).H ν).val =
      retainedLinearisingHpi hG Ω (V q₀) (current (aC S) hG (V q₀)) (rowsTo hRows ν))
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG (V q₀) α₀ a₄ B_H C₆ Ω)
    (A : lieForms hG)
    (hA : n[V q₀, A.val] < min (retainedLinearisingRadius S.L c₄ κ κ' B)
      (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)) :
    (fun W : lieForms hG => zbridgeD hG Z hRows (V q₀) (opF q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) W.val)
      =ᶠ[𝓝 A] fun W => d.D W.val := by
  have hc : Continuous (fun W : lieForms hG => n[V q₀, W.val]) :=
    (landauFieldNorm_one_continuous (V q₀)).comp continuous_subtype_val
  have hnA := hc.continuousAt.eventually_lt continuousAt_const hA
  filter_upwards [hnA] with W hW
  have hV : landauValueNorm (fun _ => 1) (-1) W.val ≤ n[V q₀, W.val] := le_max_left _ _
  have h₁ : landauValueNorm (fun _ => 1) (-1) W.val ≤ retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B :=
    hV.trans (hW.le.trans (min_le_right _ _))
  have h₂ : landauValueNorm (fun _ => 1) (-1) W.val ≤ retainedLinearisingRadius S.L c₄ κ κ' B :=
    hV.trans (hW.le.trans (min_le_left _ _))
  obtain ⟨hb, he, -, hu⟩ := zbridge_linearising hWide hRM hn hZ hRows hFP hH W.val W.property h₂
  exact retained_background_linearising_agrees hG d _ W.val W.property _ h₁ hb he hu

include hWide hRM hn hZ in
/-- **The gradient of the triple is the chart's at the bonds of `Ω`**, at a small point which is a form of `Ω`. -/
theorem zbridge_grad (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s opF β B θ γ c₄ κ κ' a₅ C₇ D)
    (hH : ∀ ν : (retainedTripleSetRows (S := S) Z → Mat), ((opF q₀).H ν).val =
      retainedLinearisingHpi hG Ω (V q₀) (current (aC S) hG (V q₀)) (rowsTo hRows ν))
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG (V q₀) α₀ a₄ B_H C₆ Ω)
    (A : retainedTripleFineSpace hG Z) (hAΩ : A.val ∈ retainedTripleFineSpace hG Ω)
    (hA : n[V q₀, A.val] < min (retainedLinearisingRadius S.L c₄ κ κ' B)
      (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)) :
    piF1 hG (S.ef ⁻¹' Ω) (retainedTripleSetGradient hG Z (V q₀) (current (aC S) hG (V q₀)) (opF q₀)
      (fun X => tripleDcan hG Z (V q₀) (opF q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
        (retainedTripleCompress hG Z X)) A).val =
    (retainedTripleGradient hG Ω (V q₀) (current (aC S) hG (V q₀))
      (retainedBackgroundTripleOperators hG Ω (V q₀) (current (aC S) hG (V q₀))) d.D
        ⟨A.val, hAΩ⟩).val := by
  set J := current (aC S) hG (V q₀)
  set bg := retainedBackgroundTripleOperators hG Ω (V q₀) J
  set Dc := fun X => tripleDcan hG Z (V q₀) (opF q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
    (retainedTripleCompress hG Z X)
  have hAlie : A.val ∈ lieForms hG := retainedTripleFineSpace_mem_lie hG Z A
  have hP : retainedLieProjection hG A.val = ⟨A.val, hAlie⟩ := retainedLieProjection_self hG ⟨A.val, hAlie⟩
  have hnear := zbridge_near hWide hRM hn hZ hRows hFP hH d ⟨A.val, hAlie⟩ hA
  have hl2 : ∀ μ : Rows, retainedTripleLift hG Ω bg μ = retainedLinearisingHpi hG Ω (V q₀) J μ := fun μ =>
    congrArg (fun H : Rows →ₗ[ℂ] Forms => H μ) (retained_background_triple_lift hG Ω (V q₀) J)
  have he : (fun W : lieForms hG => retainedTripleSetPotential hG Z (V q₀) J (opF q₀) Dc W.val)
      =ᶠ[𝓝 (retainedLieProjection hG A.val)] fun W => retainedTriplePotential hG Ω (V q₀) J bg d.D W.val := by
    rw [hP]
    refine hnear.mono fun W hW => ?_
    have hW' : rowsTo hRows (Dc W.val) = d.D W.val := hW
    unfold retainedTripleSetPotential retainedTriplePotential Vpot
    simp only [setLift_apply hRows hH, hl2, rowsTo_sub, quadratic_rowsTo, hW']
  show piF1 hG (S.ef ⁻¹' Ω) (piF1 hG (S.ef ⁻¹' Z) (retainedPotentialGradient hG
      (fun W => retainedTripleSetPotential hG Z (V q₀) J (opF q₀) Dc W.val) (retainedLieProjection hG A.val))) =
    piF1 hG (S.ef ⁻¹' Ω) (retainedPotentialGradient hG
      (fun W => retainedTriplePotential hG Ω (V q₀) J bg d.D W.val) (retainedLieProjection hG A.val))
  rw [WalkFamilies.piF1_piF1_sub (hG := hG) hZ]
  unfold retainedPotentialGradient
  rw [he.fderiv_eq (𝕜 := ℂ)]

include hWide hRM hn hZ in
/-- **A fixed point of the map of the triple is a fixed point of the chart's map `Φ₀`.** -/
theorem zbridge_fixed (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s opF β B θ γ c₄ κ κ' a₅ C₇ D)
    (hH : ∀ ν : (retainedTripleSetRows (S := S) Z → Mat), ((opF q₀).H ν).val =
      retainedLinearisingHpi hG Ω (V q₀) (current (aC S) hG (V q₀)) (rowsTo hRows ν))
    (hGr : ∀ X : Forms, ((opF q₀).green (retainedTripleCompress hG Z X)).val =
      retainedSecondProjectedGreen hG Ω (V q₀) (current (aC S) hG (V q₀)) X)
    (hs : retainedTripleSource (V q₀) (s q₀) = current (aC S) hG (V q₀))
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG (V q₀) α₀ a₄ B_H C₆ Ω)
    (Abar f A : retainedTripleFineSpace hG Z) (hBΩ : Abar.val ∈ retainedTripleFineSpace hG Ω)
    (hfΩ : f.val ∈ retainedTripleFineSpace hG Ω) (hAΩ : A.val ∈ retainedTripleFineSpace hG Ω)
    (hfix : tripleFixedMapCan hG Z (V q₀) (s q₀) (opF q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) Abar f A = A)
    (hA : n[V q₀, (A + Abar).val] < min (retainedLinearisingRadius S.L c₄ κ κ' B)
      (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)) :
    retainedTripleFixedMap hG Ω (V q₀) (current (aC S) hG (V q₀))
      (retainedBackgroundTripleOperators hG Ω (V q₀) (current (aC S) hG (V q₀))) d.D
      ⟨Abar.val, hBΩ⟩ ⟨f.val, hfΩ⟩ ⟨A.val, hAΩ⟩ = ⟨A.val, hAΩ⟩ := by
  set J := current (aC S) hG (V q₀)
  set bg := retainedBackgroundTripleOperators hG Ω (V q₀) J
  have hSΩ : (A + Abar).val ∈ retainedTripleFineSpace hG Ω := (retainedTripleFineSpace hG Ω).add_mem hAΩ hBΩ
  have hg := zbridge_grad hWide hRM hn hZ hRows hFP hH d (A + Abar) hSΩ hA
  have hq := setQuadOp_eq hRows hH
  have hgv : ∀ X : retainedTripleFineSpace hG Z, ((opF q₀).green X).val =
      retainedSecondProjectedGreen hG Ω (V q₀) J X.val := fun X => by
    conv_lhs => rw [← compress_self X]
    exact hGr X.val
  have hbv : ∀ X : retainedTripleFineSpace hG Ω, (bg.green X).val =
      retainedSecondProjectedGreen hG Ω (V q₀) J X.val := fun X => by
    conv_lhs => rw [← compress_self X]
    exact retained_background_triple_green hG Ω (V q₀) J X.val
  apply Subtype.ext
  have hfv := congrArg Subtype.val hfix
  unfold tripleFixedMapCan at hfv
  rw [hs] at hfv
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg] at hfv
  rw [hGr, hgv, hq, ← retained_nested_projected_green_compress hG Ω (V q₀) J (retainedTripleSetGradient hG Z _ _ _ _ _).val] at hfv
  unfold retainedTripleFixedMap
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg]
  rw [retained_background_triple_green, hbv]
  have harg : ((⟨A.val, hAΩ⟩ : retainedTripleFineSpace hG Ω) + ⟨Abar.val, hBΩ⟩) = ⟨(A + Abar).val, hSΩ⟩ := Subtype.ext rfl
  rw [harg, ← hg]
  exact hfv

include hWide hRM hn hZ in
/-- **The function of the triple on `Z` is the critical solution of `thm:critical`**: on a wide domain `Ω`, for a triple on a
set `Z` which contains the fine sites of `Ω` and the first ends of its layer bonds, with the conclusions of
`prop:triple-set` at the pair, whose operators are those of `thm:critical` and whose source is the current, and for
data `ν` and the force `f = G̃𝐉` small enough for the balls of the triple and of the chart. -/
theorem tripleSolCan_eq_critical (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s opF β B θ γ c₄ κ κ' a₅ C₇ D)
    (hH : ∀ ν : (retainedTripleSetRows (S := S) Z → Mat), ((opF q₀).H ν).val =
      retainedLinearisingHpi hG Ω (V q₀) (current (aC S) hG (V q₀)) (rowsTo hRows ν))
    (hGr : ∀ X : Forms, ((opF q₀).green (retainedTripleCompress hG Z X)).val =
      retainedSecondProjectedGreen hG Ω (V q₀) (current (aC S) hG (V q₀)) X)
    (hs : retainedTripleSource (V q₀) (s q₀) = current (aC S) hG (V q₀))
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG (V q₀) α₀ a₄ B_H C₆ Ω)
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (ν : (retainedTripleSetRows (S := S) Z → Mat))
    (hH₀ : ((opF q₀).H₀ ν).val = dirichletH0 hG Ω (V q₀) (retainedLayerExtendL Ω (rowsTo hRows ν)))
    (f : retainedTripleFineSpace hG Z)
    (hfv : f.val = retainedSecondProjectedGreen hG Ω (V q₀) (current (aC S) hG (V q₀)) (current (aC S) hG (V q₀)))
    (hB5 : n[V q₀, ((opF q₀).H₀ ν).val] ≤ a₅) (hf5 : n[V q₀, f.val] ≤ a₅ / 4)
    (hB4 : n[V q₀, ((opF q₀).H₀ ν).val] ≤ a₄)
    (hbud : 2 * n[V q₀, f.val] + C₇ * (γ * n[V q₀, ((opF q₀).H₀ ν).val] + n[V q₀, ((opF q₀).H₀ ν).val] ^ 2) ≤ a₄)
    (hbud' : 2 * n[V q₀, f.val] + C₇ * (γ * n[V q₀, ((opF q₀).H₀ ν).val] + n[V q₀, ((opF q₀).H₀ ν).val] ^ 2) +
      n[V q₀, ((opF q₀).H₀ ν).val] < min (retainedLinearisingRadius S.L c₄ κ κ' B)
        (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)) :
    (tripleSolCan hG Z (V q₀) (s q₀) (opF q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ ν f).val =
      retainedCriticalSolution d (rowsTo hRows ν) := by
  set J := current (aC S) hG (V q₀)
  set bg := retainedBackgroundTripleOperators hG Ω (V q₀) J
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  set Bz := (opF q₀).H₀ ν
  obtain ⟨-, hFfix, hFbd⟩ := WalkFamilies.tripleFcan_spec hFP ha₅ h4 hB5 hf5
  set Fz := tripleFcan hG Z (V q₀) (s q₀) (opF q₀) a₃ a₅ Bz f
  have hF4 : n[V q₀, Fz.val] ≤ a₄ := hFbd.trans hbud
  have hAB' : n[V q₀, Fz.val + Bz.val] < min a₃ (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) := by
    have h1 := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) Fz.val Bz.val
    have h2 : n[V q₀, Fz.val] + n[V q₀, Bz.val] ≤ 2 * n[V q₀, f.val] +
        C₇ * (γ * n[V q₀, Bz.val] + n[V q₀, Bz.val] ^ 2) + n[V q₀, Bz.val] := by
      linarith only [hFbd]
    exact lt_of_le_of_lt (h1.trans h2) hbud'
  have hAB : n[V q₀, (Fz + Bz).val] < min a₃ (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) := by
    rw [Submodule.coe_add]; exact hAB'
  have hBv : (bg.H₀ (rowsTo hRows ν)).val = Bz.val := (retained_background_triple_H₀ hG Ω (V q₀) J (rowsTo hRows ν)).trans hH₀.symm
  -- the fields are forms of `Ω`
  have hGΩ : ∀ X : Forms, retainedSecondProjectedGreen hG Ω (V q₀) J X ∈ retainedTripleFineSpace hG Ω := fun X => by
    rw [← retained_background_triple_green hG Ω (V q₀) J X]
    exact (bg.green (retainedTripleCompress hG Ω X)).prop
  have hBΩ : Bz.val ∈ retainedTripleFineSpace hG Ω := hBv ▸ (bg.H₀ (rowsTo hRows ν)).prop
  have hfΩ : f.val ∈ retainedTripleFineSpace hG Ω := by rw [hfv]; exact hGΩ _
  have hgΩ : ∀ X : retainedTripleFineSpace hG Z, ((opF q₀).green X).val ∈ retainedTripleFineSpace hG Ω := fun X => by
    rw [← compress_self X, hGr]
    exact hGΩ _
  have hFΩ : Fz.val ∈ retainedTripleFineSpace hG Ω := by
    have h := congrArg Subtype.val hFfix
    unfold tripleFixedMapCan at h
    simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg] at h
    rw [← h]
    exact (retainedTripleFineSpace hG Ω).sub_mem
      ((retainedTripleFineSpace hG Ω).add_mem ((retainedTripleFineSpace hG Ω).neg_mem hfΩ) (hgΩ _)) (hgΩ _)
  have hBeq : bg.H₀ (rowsTo hRows ν) = ⟨Bz.val, hBΩ⟩ := Subtype.ext hBv
  have hABlie : (Fz + Bz).val ∈ lieForms hG := retainedTripleFineSpace_mem_lie hG Z (Fz + Bz)
  have hDeq : zbridgeD hG Z hRows (V q₀) (opF q₀) a₃ (Fz + Bz).val = d.D (Fz + Bz).val :=
    (zbridge_near hWide hRM hn hZ hRows hFP hH d ⟨(Fz + Bz).val, hABlie⟩ hAB).self_of_nhds
  have hDlie : ∀ c, d.D (Fz + Bz).val c ∈ G.lieC := by
    rw [← hDeq]
    have hnv : landauValueNorm (fun _ => 1) (-1) (Fz + Bz).val ≤ a₃ :=
      (le_max_left _ _ : landauValueNorm (fun _ => 1) (-1) (Fz + Bz).val ≤ n[V q₀, (Fz + Bz).val]).trans
        (hAB.le.trans (min_le_left _ _))
    exact (zbridge_linearising hWide hRM hn hZ hRows hFP hH (Fz + Bz).val hABlie hnv).2.2.1
  have hfix := zbridge_fixed hWide hRM hn hZ hRows hFP hH hGr hs d Bz f Fz hBΩ hfΩ hFΩ hFfix hAB
  have key := retained_background_triple_solution_eq_of_small_triple hG (V q₀) d bg d.D
    (fun _ _ => ⟨Fz.val, hFΩ⟩) ⟨f.val, hfΩ⟩ (rowsTo hRows ν)
    (retained_background_triple_lift hG Ω (V q₀) J) (retained_background_triple_H₀ hG Ω (V q₀) J (rowsTo hRows ν))
    (fun E => retained_background_triple_green hG Ω (V q₀) J E) hfv
  simp only at key
  rw [hBeq] at key
  have hsum : (⟨Fz.val, hFΩ⟩ + ⟨Bz.val, hBΩ⟩ :
      retainedTripleFineSpace hG Ω).val = (Fz + Bz).val := rfl
  have hres := key hB4 hF4 hfix
    (Filter.EventuallyEq.rfl) (by rw [hsum]; exact hDlie)
  rw [← hres]
  have hDeq' : rowsTo hRows (tripleDcan hG Z (V q₀) (opF q₀) a₃ (retainedTripleCompress hG Z (Fz.val + Bz.val))) =
      d.D (Fz.val + Bz.val) := by
    rw [← Submodule.coe_add]; exact hDeq
  unfold tripleSolCan retainedTripleSolution
  dsimp only
  rw [hBeq]
  simp only [Submodule.coe_sub, Submodule.coe_add]
  rw [hH, retained_background_triple_H, hDeq']

end Bridge

end

end CoreLean.RetainedVariational
