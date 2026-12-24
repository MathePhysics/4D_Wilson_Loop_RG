module

public import CoreLean.ParamFieldT
public import CoreLean.RetainedBackgroundLinearisingAgreement
public import CoreLean.RetainedBackgroundTripleOperators
public import CoreLean.RetainedDivergenceFixedFieldNorm

@[expose] public section

/-! # `lem:remainder-local`(i), RL3-3: the function of a triple on a set with all rows is the critical solution

The proof of `lem:remainder-local`(i): "at `s = (1, …, 1)` the operators with parameters are these operators and
`ℋ_n((1, …, 1); 𝔟) = ℋ_n(𝔟)`", and then `prop:action-fluctuation` is applied to `ℋ_n(𝔟)`; the definition of triples
(`def:operator-triple`, after it): "Its functions with the source `𝔣 = G̃𝐉` are those of that proposition, and `Φ` is
the map `Φ₀`".

The function of `prop:parameter-field` is that of a triple on the set `Z(σ)` (`tripleSolCan`, rows `retainedTripleSetRows
Z`), and `thm:critical` is formed on the torus (rows `retainedLayerBonds S 𝕋`, `retainedCriticalSolution`). Here `Z` is a
set whose preimage is every fine site and which contains the first end of every bond of the layers (as `Z(σ₀)` does,
`ParamZUniv`), so that the rows of `Z` are all the bonds of the layers (`rowsTo`, `rowsFrom`). If the operators of the
triple are those of `thm:critical` (`H = H_π`, `H₀ = dirichletH0`, `G̃` the projected second Green operator) and the
source is the current, then the linearising step of the triple solves the linearising equation of the chart and agrees
with the chart's near the solution (`zbridge_linearising`), the triple's quadratic operator and gradient are the
chart's, so the fixed point of the triple is a fixed point of the chart's map `Φ₀`, and
`retained_background_triple_solution_eq_of_small_triple` gives `tripleSolCan_eq_critical`. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  RetainedGauge WalkLocal PairConcrete SFBounds BlockFormDirichlet SmallFieldBlocks Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "n[" U "," A "]" => landauFieldNorm U (fun _ => 1) A
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms

section RowMaps

variable {Z : Set (Tor (ellT S.L S.mT))} (hRows : ∀ c : LBond S, c.1.2.1 ∈ Z)

/-- The rows of `Z` as the bonds of the layers. -/
def rowsTo (ν : (retainedTripleSetRows (S := S) Z → Mat)) : Rows := fun c => ν ⟨c.val, hRows c.val⟩

omit [NeZero N] in
theorem rowsTo_sub (ν μ : (retainedTripleSetRows (S := S) Z → Mat)) : rowsTo hRows (ν - μ) = rowsTo hRows ν - rowsTo hRows μ := rfl

theorem rowsTo_piFun (hG : G.LieInput) (ν : (retainedTripleSetRows (S := S) Z → Mat)) :
    rowsTo hRows (piFun hG (retainedTripleSetRows Z) ν) = piFun hG (retainedLayerBonds S Ω) (rowsTo hRows ν) := rfl

omit [NeZero N] in
theorem rowsTo_injective {ν μ : (retainedTripleSetRows (S := S) Z → Mat)} (h : rowsTo hRows ν = rowsTo hRows μ) : ν = μ := by
  funext c
  exact congrFun h ⟨c.val, Set.mem_univ _, Set.mem_univ _⟩

omit [NeZero N] in
theorem rowsTo_surj (ν : Rows) : rowsTo hRows (fun c => ν ⟨c.val, Set.mem_univ _, Set.mem_univ _⟩) = ν := rfl

omit [NeZero N] in
theorem rowsTo_lie (ν : (retainedTripleSetRows (S := S) Z → Mat)) : (∀ c, rowsTo hRows ν c ∈ G.lieC) ↔ ∀ c, ν c ∈ G.lieC :=
  ⟨fun h c => h ⟨c.val, Set.mem_univ _, Set.mem_univ _⟩, fun h c => h _⟩

omit [NeZero N] in
theorem layerNorm_rowsTo (w : Bp S → ℝ) (ν : (retainedTripleSetRows (S := S) Z → Mat)) :
    retainedLinearisingLayerNorm Ω w (rowsTo hRows ν) = retainedTripleSetLayerNorm Z w ν := by
  unfold retainedLinearisingLayerNorm retainedTripleSetLayerNorm
  congr 1
  ext t
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c.val, hRows c.val⟩, rfl⟩
  · rintro ⟨c, rfl⟩
    exact ⟨⟨c.val, Set.mem_univ _, Set.mem_univ _⟩, rfl⟩

theorem remainder_rowsTo (V : Cfg) (X : Forms) :
    rowsTo hRows (retainedTripleSetRemainder Z V X) = retainedConstraintRemainder Ω V X := rfl

theorem quadratic_rowsTo (V : Cfg) (X : Forms) :
    rowsTo hRows (retainedTripleSetQuadratic Z V X X) = retainedConstraintQuadratic Ω V X X := rfl

end RowMaps

/-- `H_π` reads its data through the projection to `𝔤^c` only. -/
theorem Hpi_piFun (hG : G.LieInput) (U : Cfg) (J : Forms) (ν : Rows) :
    retainedLinearisingHpi hG Ω U J (piFun hG (retainedLayerBonds S Ω) ν) = retainedLinearisingHpi hG Ω U J ν := by
  have h1 := retained_background_triple_H hG Ω U J (piFun hG (retainedLayerBonds S Ω) ν)
  have h2 := congrArg (fun H : Rows →ₗ[ℂ] Forms => H ν) (retained_background_triple_lift hG Ω U J)
  exact h1.symm.trans h2

section Bridge

variable {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))} (hZ : S.ef ⁻¹' Z = Set.univ) (hRows : ∀ c : LBond S, c.1.2.1 ∈ Z)

include hZ in
/-- On a set whose preimage is every fine site, the compression to it is the compression to the torus. -/
theorem compress_val_eq (X : Forms) :
    (retainedTripleCompress hG Z X).val = (retainedTripleCompress hG Ω X).val := by
  show piF1 hG (S.ef ⁻¹' Z) X = piF1 hG (S.ef ⁻¹' Ω) X
  rw [hZ, Set.preimage_univ]

include hZ in
theorem mem_space_univ (A : retainedTripleFineSpace hG Z) : A.val ∈ retainedTripleFineSpace hG Ω := by
  obtain ⟨Y, hY⟩ := A.property
  refine ⟨Y, ?_⟩
  rw [← hY]
  show piF1 hG (S.ef ⁻¹' Ω) Y = piF1 hG (S.ef ⁻¹' Z) Y
  rw [hZ, Set.preimage_univ]

include hZ in
/-- A lie-valued form is its own compression to `Z`. -/
theorem compress_lie (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC) : (retainedTripleCompress hG Z A).val = A := by
  rw [compress_val_eq hZ]
  funext i x
  change piF1 hG (S.ef ⁻¹' Ω) A i x = A i x
  rw [Set.preimage_univ, piF1_univ_apply S, RelativeAverage.piProj_self hG (hA i x)]

variable {U : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)} {op : RetainedTripleSetOperators hG Z}
  (hH : ∀ ν : (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ), (op.H ν).val = retainedLinearisingHpi hG (Set.univ : Set (Tor (ellT S.L S.mT))) U J (rowsTo hRows ν))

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
def zbridgeD (hG : G.LieInput) (Z : Set Torus) (hRows : ∀ c : LBond S, c.1.2.1 ∈ Z) (U : Cfg)
    (op : RetainedTripleSetOperators hG Z) (a₃ : ℝ) (A : Forms) : Rows :=
  rowsTo hRows (tripleDcan hG Z U op a₃ (retainedTripleCompress hG Z A))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {q₀ : E} {V : E → Config N (SequenceAverages.N0 S)} {s : E → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {opF : E → RetainedTripleSetOperators hG Z} {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ)}

include hZ in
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
  have hAz : Az.val = A := compress_lie hZ A hA
  have hAzn : landauValueNorm (fun _ => 1) (-1) Az.val ≤ a₃ := by rw [hAz]; exact hAn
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
  · rw [hD2, layerNorm_rowsTo]
    exact hb
  · rw [hD2]
    conv_lhs => rw [he]
    rw [remainder_rowsTo, Submodule.coe_sub, hAz, hH]
  · rw [hD2]
    exact (rowsTo_lie hRows _).2 hLie
  · intro ν hν hνn hνe
    set μ : (retainedTripleSetRows (S := S) Z → Mat) := fun c => ν ⟨c.val, Set.mem_univ _, Set.mem_univ _⟩
    have hμν : rowsTo hRows μ = ν := rowsTo_surj hRows ν
    have hμL : ∀ c, μ c ∈ G.lieC := (rowsTo_lie hRows μ).1 (by rw [hμν]; exact hν)
    have hμn : retainedTripleSetLayerNorm Z (fun _ => 1) μ ≤ a₃ := by
      rw [← layerNorm_rowsTo hRows, hμν]
      exact hνn
    have hμe : μ = retainedTripleSetRemainder Z (V q₀) (Az - (opF q₀).H μ).val := by
      apply rowsTo_injective hRows
      rw [remainder_rowsTo, Submodule.coe_sub, hAz, hH, hμν]
      exact hνe
    rw [hD2, ← hUni μ hμL hμn hμe, hμν]


include hZ in
/-- **Near a small form with values in `𝔤^c` the linearising step of the triple is the chart's.** -/
theorem zbridge_near (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s opF β B θ γ c₄ κ κ' a₅ C₇ D)
    (hH : ∀ ν : (retainedTripleSetRows (S := S) Z → Mat), ((opF q₀).H ν).val =
      retainedLinearisingHpi hG Ω (V q₀) (current (aC S) hG (V q₀)) (rowsTo hRows ν))
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG (V q₀) α₀ a₄ B_H C₆)
    (A : lieForms hG)
    (hA : n[V q₀, A.val] < min (retainedLinearisingRadius S.L c₄ κ κ' B)
      (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)) :
    (fun W : lieForms hG => zbridgeD hG Z hRows (V q₀) (opF q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) W.val)
      =ᶠ[𝓝 A] fun W => d.D W.val := by
  have hc : Continuous (fun W : lieForms hG => n[V q₀, W.val]) :=
    (landauFieldNorm_one_continuous (V q₀)).comp continuous_subtype_val
  have hn := hc.continuousAt.eventually_lt continuousAt_const hA
  filter_upwards [hn] with W hW
  have hV : landauValueNorm (fun _ => 1) (-1) W.val ≤ n[V q₀, W.val] := le_max_left _ _
  have h₁ : landauValueNorm (fun _ => 1) (-1) W.val ≤ retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B :=
    hV.trans (hW.le.trans (min_le_right _ _))
  have h₂ : landauValueNorm (fun _ => 1) (-1) W.val ≤ retainedLinearisingRadius S.L c₄ κ κ' B :=
    hV.trans (hW.le.trans (min_le_left _ _))
  obtain ⟨hb, he, -, hu⟩ := zbridge_linearising hZ hRows hFP hH W.val W.property h₂
  exact retained_background_linearising_agrees hG d _ W.val W.property _ h₁ hb he hu

omit [NeZero N] in
/-- An element of the space of `Z` is its own compression. -/
theorem compress_self (X : retainedTripleFineSpace hG Z) : retainedTripleCompress hG Z X.val = X := by
  apply Subtype.ext
  obtain ⟨Y, hY⟩ := X.property
  show piF1 hG (S.ef ⁻¹' Z) X.val = X.val
  rw [← hY, piF1_idem]

include hZ in
/-- **The gradient of the triple is the chart's** at a small point. -/
theorem zbridge_grad (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s opF β B θ γ c₄ κ κ' a₅ C₇ D)
    (hH : ∀ ν : (retainedTripleSetRows (S := S) Z → Mat), ((opF q₀).H ν).val =
      retainedLinearisingHpi hG Ω (V q₀) (current (aC S) hG (V q₀)) (rowsTo hRows ν))
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG (V q₀) α₀ a₄ B_H C₆)
    (A : retainedTripleFineSpace hG Z)
    (hA : n[V q₀, A.val] < min (retainedLinearisingRadius S.L c₄ κ κ' B)
      (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)) :
    (retainedTripleSetGradient hG Z (V q₀) (current (aC S) hG (V q₀)) (opF q₀)
      (fun X => tripleDcan hG Z (V q₀) (opF q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
        (retainedTripleCompress hG Z X)) A).val =
    (retainedTripleGradient hG Ω (V q₀) (current (aC S) hG (V q₀))
      (retainedBackgroundTripleOperators hG Ω (V q₀) (current (aC S) hG (V q₀))) d.D
        ⟨A.val, mem_space_univ hZ A⟩).val := by
  set J := current (aC S) hG (V q₀)
  set bg := retainedBackgroundTripleOperators hG Ω (V q₀) J
  set Dc := fun X => tripleDcan hG Z (V q₀) (opF q₀) (retainedLinearisingRadius S.L c₄ κ κ' B)
    (retainedTripleCompress hG Z X)
  have hAlie : A.val ∈ lieForms hG := retainedTripleFineSpace_mem_lie hG Z A
  have hP : retainedLieProjection hG A.val = ⟨A.val, hAlie⟩ := retainedLieProjection_self hG ⟨A.val, hAlie⟩
  have hnear := zbridge_near hZ hRows hFP hH d ⟨A.val, hAlie⟩ hA
  have hl2 : ∀ μ : Rows, retainedTripleLift hG Ω bg μ = retainedLinearisingHpi hG Ω (V q₀) J μ := fun μ =>
    congrArg (fun H : Rows →ₗ[ℂ] Forms => H μ) (retained_background_triple_lift hG Ω (V q₀) J)
  have he : (fun W : lieForms hG => retainedTripleSetPotential hG Z (V q₀) J (opF q₀) Dc W.val)
      =ᶠ[𝓝 (retainedLieProjection hG A.val)] fun W => retainedTriplePotential hG Ω (V q₀) J bg d.D W.val := by
    rw [hP]
    refine hnear.mono fun W hW => ?_
    have hW' : rowsTo hRows (Dc W.val) = d.D W.val := hW
    unfold retainedTripleSetPotential retainedTriplePotential Vpot
    simp only [setLift_apply hRows hH, hl2, rowsTo_sub, quadratic_rowsTo, hW']
  show (retainedTripleCompress hG Z (retainedPotentialGradient hG
      (fun W => retainedTripleSetPotential hG Z (V q₀) J (opF q₀) Dc W.val) (retainedLieProjection hG A.val))).val =
    (retainedTripleCompress hG Ω (retainedPotentialGradient hG
      (fun W => retainedTriplePotential hG Ω (V q₀) J bg d.D W.val) (retainedLieProjection hG A.val))).val
  rw [compress_val_eq hZ]
  unfold retainedPotentialGradient
  rw [he.fderiv_eq (𝕜 := ℂ)]

include hZ in
/-- **A fixed point of the map of the triple is a fixed point of the chart's map `Φ₀`.** -/
theorem zbridge_fixed (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s opF β B θ γ c₄ κ κ' a₅ C₇ D)
    (hH : ∀ ν : (retainedTripleSetRows (S := S) Z → Mat), ((opF q₀).H ν).val =
      retainedLinearisingHpi hG Ω (V q₀) (current (aC S) hG (V q₀)) (rowsTo hRows ν))
    (hGr : ∀ X : Forms, ((opF q₀).green (retainedTripleCompress hG Z X)).val =
      retainedSecondProjectedGreen hG Ω (V q₀) (current (aC S) hG (V q₀)) X)
    (hs : retainedTripleSource (V q₀) (s q₀) = current (aC S) hG (V q₀))
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG (V q₀) α₀ a₄ B_H C₆)
    (Abar f A : retainedTripleFineSpace hG Z)
    (hfix : tripleFixedMapCan hG Z (V q₀) (s q₀) (opF q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) Abar f A = A)
    (hA : n[V q₀, (A + Abar).val] < min (retainedLinearisingRadius S.L c₄ κ κ' B)
      (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B)) :
    retainedTripleFixedMap hG Ω (V q₀) (current (aC S) hG (V q₀))
      (retainedBackgroundTripleOperators hG Ω (V q₀) (current (aC S) hG (V q₀))) d.D
      ⟨Abar.val, mem_space_univ hZ Abar⟩ ⟨f.val, mem_space_univ hZ f⟩ ⟨A.val, mem_space_univ hZ A⟩ =
      ⟨A.val, mem_space_univ hZ A⟩ := by
  set J := current (aC S) hG (V q₀)
  set bg := retainedBackgroundTripleOperators hG Ω (V q₀) J
  have hg := zbridge_grad hZ hRows hFP hH d (A + Abar) hA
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
  rw [hGr, hgv, hq] at hfv
  unfold retainedTripleFixedMap
  simp only [Submodule.coe_sub, Submodule.coe_add, Submodule.coe_neg]
  rw [retained_background_triple_green, hbv]
  have harg : ((⟨A.val, mem_space_univ hZ A⟩ : retainedTripleFineSpace hG Ω) + ⟨Abar.val, mem_space_univ hZ Abar⟩) =
      ⟨(A + Abar).val, mem_space_univ hZ (A + Abar)⟩ := Subtype.ext rfl
  rw [harg, ← hg]
  exact hfv

include hZ in
/-- **The function of the triple on `Z` is the critical solution of `thm:critical`**: for a triple on a set `Z` whose
preimage is every fine site and which contains the first ends of all bonds of the layers, with the conclusions of
`prop:triple-set` at the pair, whose operators are those of `thm:critical` and whose source is the current, and for
data `ν` and the force `f = G̃𝐉` small enough for the balls of the triple and of the chart. -/
theorem tripleSolCan_eq_critical (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s opF β B θ γ c₄ κ κ' a₅ C₇ D)
    (hH : ∀ ν : (retainedTripleSetRows (S := S) Z → Mat), ((opF q₀).H ν).val =
      retainedLinearisingHpi hG Ω (V q₀) (current (aC S) hG (V q₀)) (rowsTo hRows ν))
    (hGr : ∀ X : Forms, ((opF q₀).green (retainedTripleCompress hG Z X)).val =
      retainedSecondProjectedGreen hG Ω (V q₀) (current (aC S) hG (V q₀)) X)
    (hs : retainedTripleSource (V q₀) (s q₀) = current (aC S) hG (V q₀))
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG (V q₀) α₀ a₄ B_H C₆)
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
  have hBeq : bg.H₀ (rowsTo hRows ν) = ⟨Bz.val, mem_space_univ hZ Bz⟩ := Subtype.ext hBv
  have hABlie : (Fz + Bz).val ∈ lieForms hG := retainedTripleFineSpace_mem_lie hG Z (Fz + Bz)
  have hDeq : zbridgeD hG Z hRows (V q₀) (opF q₀) a₃ (Fz + Bz).val = d.D (Fz + Bz).val :=
    (zbridge_near hZ hRows hFP hH d ⟨(Fz + Bz).val, hABlie⟩ hAB).self_of_nhds
  have hDlie : ∀ c, d.D (Fz + Bz).val c ∈ G.lieC := by
    rw [← hDeq]
    have hn : landauValueNorm (fun _ => 1) (-1) (Fz + Bz).val ≤ a₃ :=
      (le_max_left _ _ : landauValueNorm (fun _ => 1) (-1) (Fz + Bz).val ≤ n[V q₀, (Fz + Bz).val]).trans
        (hAB.le.trans (min_le_left _ _))
    exact (zbridge_linearising hZ hRows hFP hH (Fz + Bz).val hABlie hn).2.2.1
  have hfix := zbridge_fixed hZ hRows hFP hH hGr hs d Bz f Fz hFfix hAB
  have key := retained_background_triple_solution_eq_of_small_triple hG (V q₀) d bg d.D
    (fun _ _ => ⟨Fz.val, mem_space_univ hZ Fz⟩) ⟨f.val, mem_space_univ hZ f⟩ (rowsTo hRows ν)
    (retained_background_triple_lift hG Ω (V q₀) J) (retained_background_triple_H₀ hG Ω (V q₀) J (rowsTo hRows ν))
    (fun E => retained_background_triple_green hG Ω (V q₀) J E) hfv
  simp only at key
  rw [hBeq] at key
  have hsum : (⟨Fz.val, mem_space_univ hZ Fz⟩ + ⟨Bz.val, mem_space_univ hZ Bz⟩ :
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
