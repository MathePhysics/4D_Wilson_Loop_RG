/-
Copyright (c) 2026. All rights reserved.
-/
module

public import CoreLean.RetainedTripleSet
public import CoreLean.WalkVFacAssembly
public import CoreLean.KindSeminorm

@[expose] public section

/-!
# The functions of a triple at one point

`prop:parameter-field`(iii) asks for one function `ℋ_n(s; 𝔟)` of the parameters, the quadruple, and `𝔟`. The
conclusions of `prop:triple-set` (`RetainedTripleSetFixedPointsAt`) give the functions `D`, `F`, `sol` of a family on
a parameter space `E`, unique at the base point only. Here the functions are defined at one point `(V, s, op)` by those
uniqueness clauses: `tripleDcan` (the linearising step), `tripleFixedMapCan` (the map of the fixed point),
`tripleFcan` (its fixed point), `tripleSolCan` (the reconstructed solution). At the base point of a family with the
conclusions they are the functions of the family (`tripleDcan_eq_of`, `tripleFcan_eq_of`, `tripleSolCan_eq`).
-/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  BlockFormDirichlet BlockHolonomies ConcretePairing SmallFieldBlocks SFBounds
  LatticePaths Transports Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- **The linearising step at one point**: the solution `ν` of `ν = 𝒞(A - Hν)` with values in `𝔤^c` and
`‖ν‖ ≤ a₃`, if there is one (`prop:triple-set`, the function `D`). -/
def tripleDcan (hG : G.LieInput) (Z : Set Torus) (V : Cfg) (op : RetainedTripleSetOperators hG Z) (a₃ : ℝ)
    (A : Space[hG,Z]) : Rows[Z] :=
  if h : ∃ ν : Rows[Z], (∀ c, ν c ∈ G.lieC) ∧ retainedTripleSetLayerNorm Z (fun _ => 1) ν ≤ a₃ ∧
      ν = retainedTripleSetRemainder Z V (A - op.H ν).val then h.choose else 0

/-- **The map of the fixed point at one point**: `A ↦ -f + G̃ 𝒬(Ā) - G̃ ∇𝖵(A + Ā)`, with the linearising step
`tripleDcan` (the map `Φ` of `prop:triple-set`). -/
def tripleFixedMapCan (hG : G.LieInput) (Z : Set Torus) (V : Cfg) (s : Source)
    (op : RetainedTripleSetOperators hG Z) (a₃ : ℝ) (Abar f A : Space[hG,Z]) : Space[hG,Z] :=
  -f + op.green (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z V (retainedTripleSource V s)
      op Abar.val)) -
    op.green (retainedTripleSetGradient hG Z V (retainedTripleSource V s) op
      (fun X => tripleDcan hG Z V op a₃ (retainedTripleCompress hG Z X)) (A + Abar))

/-- **The fixed point at one point**: the fixed point `A` of `tripleFixedMapCan` with `‖A‖ ≤ a₅`, if there is one. -/
def tripleFcan (hG : G.LieInput) (Z : Set Torus) (V : Cfg) (s : Source) (op : RetainedTripleSetOperators hG Z)
    (a₃ a₅ : ℝ) (Abar f : Space[hG,Z]) : Space[hG,Z] :=
  if h : ∃ A : Space[hG,Z], landauFieldNorm V (fun _ => 1) A.val ≤ a₅ ∧
      tripleFixedMapCan hG Z V s op a₃ Abar f A = A then h.choose else 0

/-- **The reconstructed solution at one point**: `A - H D(A)` with `A = F(H₀ν, f) + H₀ν` (`ℋ(ν; f)` of
`def:operator-triple`). -/
def tripleSolCan (hG : G.LieInput) (Z : Set Torus) (V : Cfg) (s : Source) (op : RetainedTripleSetOperators hG Z)
    (a₃ a₅ : ℝ) (ν : Rows[Z]) (f : Space[hG,Z]) : Space[hG,Z] :=
  let B := op.H₀ ν
  let A := tripleFcan hG Z V s op a₃ a₅ B f + B
  A - op.H (tripleDcan hG Z V op a₃ (retainedTripleCompress hG Z A.val))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))}
  {q₀ : E} {V : E → Config N (SequenceAverages.N0 S)}
  {s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {op : E → RetainedTripleSetOperators hG Z}
  {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
  {D : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)}

/-- **The linearising step at the base point is the canonical one**: every solution `ν` with values in `𝔤^c` and
`‖ν‖ ≤ a₃` is `tripleDcan`. -/
theorem tripleDcan_eq_of (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    {A : Space[hG,Z]} (hA : u[A.val] ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    {ν : Rows[Z]} (hνL : ∀ c, ν c ∈ G.lieC)
    (hνb : retainedTripleSetLayerNorm Z (fun _ => 1) ν ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (hνe : ν = retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H ν).val) :
    tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) A = ν := by
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP
  obtain ⟨hcl, -⟩ := hFP
  obtain ⟨-, -, -, -, hUni⟩ := hcl A hA
  have hex : ∃ ν : Rows[Z], (∀ c, ν c ∈ G.lieC) ∧
      retainedTripleSetLayerNorm Z (fun _ => 1) ν ≤ retainedLinearisingRadius S.L c₄ κ κ' B ∧
      ν = retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H ν).val := ⟨ν, hνL, hνb, hνe⟩
  unfold tripleDcan
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  exact (hUni _ h1 h2 h3).trans (hUni ν hνL hνb hνe).symm

/-- At the base point, `tripleDcan` is the function `D` of the conclusions. -/
theorem tripleDcan_eq_base (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    {A : Space[hG,Z]} (hA : u[A.val] ≤ retainedLinearisingRadius S.L c₄ κ κ' B) :
    tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) A = D (q₀, A) := by
  have hFP' := hFP
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP'
  obtain ⟨hcl, -⟩ := hFP'
  obtain ⟨-, hEq, hLie, hb, -⟩ := hcl A hA
  exact tripleDcan_eq_of hFP hA hLie hb hEq.self_of_nhds

/-- **The gradient depends on the germ of the linearising step** at the point (the potential reads `D` at its
argument only, `Vpot`). -/
theorem tripleSetGradient_congr {V : Cfg} {J : Forms} {op : RetainedTripleSetOperators hG Z}
    {D₁ D₂ : Forms → Rows[Z]} {A : Space[hG,Z]} (h : D₁ =ᶠ[𝓝 A.val] D₂) :
    retainedTripleSetGradient hG Z V J op D₁ A = retainedTripleSetGradient hG Z V J op D₂ A := by
  have hP : (retainedLieProjection hG A.val).val = A.val := by
    obtain ⟨X, hX⟩ := A.2
    show piF1 hG Set.univ A.val = A.val
    rw [← hX]
    exact piF1_univ_piF1 hG _ X
  have hf : (fun W : Lie[hG] => retainedTripleSetPotential hG Z V J op D₁ W.val) =ᶠ[𝓝 (retainedLieProjection hG A.val)]
      (fun W : Lie[hG] => retainedTripleSetPotential hG Z V J op D₂ W.val) := by
    have hc : Tendsto (fun W : Lie[hG] => W.val) (𝓝 (retainedLieProjection hG A.val)) (𝓝 A.val) := by
      have := (continuous_subtype_val (p := fun X => X ∈ Lie[hG])).tendsto (retainedLieProjection hG A.val)
      rwa [hP] at this
    filter_upwards [hc.eventually h] with W hW
    unfold retainedTripleSetPotential Vpot
    simp only [hW]
  have hg : retainedPotentialGradient hG (fun W : Lie[hG] => retainedTripleSetPotential hG Z V J op D₁ W.val)
      (retainedLieProjection hG A.val) =
      retainedPotentialGradient hG (fun W : Lie[hG] => retainedTripleSetPotential hG Z V J op D₂ W.val)
      (retainedLieProjection hG A.val) := by
    unfold retainedPotentialGradient
    rw [hf.fderiv_eq]
  unfold retainedTripleSetGradient
  rw [hg]

/-- The weighted supremum `u[·]` (`landauValueNorm`) is continuous. -/
theorem continuous_landauValueNorm {ι : Type*} [Finite ι] (w : Bp S → ℝ) (σ : ℝ) :
    Continuous fun f : ι → Fine → Mat => landauValueNorm w σ f := by
  let g : ι × Fine → (ι → Fine → Mat) → ℝ := fun a f =>
    landauSiteWeight w a.2 * vectorBlockSpacing S a.2 ^ (-σ) * ‖f a.1 a.2‖
  have e : ∀ f : ι → Fine → Mat, landauValueNorm w σ f = sSup {t | ∃ a : ι × Fine, True ∧ t = g a f} := by
    intro f
    unfold landauValueNorm
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, true_and, Prod.exists, g]
  simp_rw [e]
  exact CoreLean.WalkFamilies.continuous_sSup_finite (Set.toFinite _) g
    (fun a => by
      have h : Continuous fun f : ι → Fine → Mat => f a.1 a.2 := (continuous_apply a.2).comp (continuous_apply a.1)
      exact continuous_const.mul h.norm)

/-- The compression onto the fine space is continuous. -/
theorem continuous_retainedTripleCompress :
    Continuous fun X : Forms => ((retainedTripleCompress hG Z X : Space[hG,Z]) : Forms) :=
  continuous_subtype_val.comp (LinearMap.continuous_of_finiteDimensional _)

/-- **The linearising step of the family agrees with the canonical one near a point of the open ball**: if
`u[π X₀] < a₃`, then `X ↦ D(q₀, πX)` and `X ↦ tripleDcan(πX)` agree near `X₀`. -/
theorem tripleDcan_germ_base (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    {X₀ : Forms} (hX₀ : u[(retainedTripleCompress hG Z X₀ : Space[hG,Z]).val] < retainedLinearisingRadius S.L c₄ κ κ' B) :
    (fun X => D (q₀, retainedTripleCompress hG Z X)) =ᶠ[𝓝 X₀]
      fun X => tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) (retainedTripleCompress hG Z X) := by
  have hc : Continuous fun X : Forms => u[(retainedTripleCompress hG Z X : Space[hG,Z]).val] :=
    (continuous_landauValueNorm (fun _ => 1) (-1)).comp continuous_retainedTripleCompress
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hX₀)] with X hX
  exact (tripleDcan_eq_base hFP hX.le).symm

/-- **The map of the fixed point with a linearising step which agrees with `tripleDcan` near `A + Ā`** is
`tripleFixedMapCan`. -/
theorem tripleFixedMapCan_eq_of_germ {V : Cfg} {s : Source} {op : RetainedTripleSetOperators hG Z} {a₃ : ℝ}
    {Abar f A : Space[hG,Z]} {D₁ : Forms → Rows[Z]}
    (h : D₁ =ᶠ[𝓝 (A + Abar).val] fun X => tripleDcan hG Z V op a₃ (retainedTripleCompress hG Z X)) :
    -f + op.green (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z V
        (retainedTripleSource V s) op Abar.val)) -
      op.green (retainedTripleSetGradient hG Z V (retainedTripleSource V s) op D₁ (A + Abar)) =
    tripleFixedMapCan hG Z V s op a₃ Abar f A := by
  unfold tripleFixedMapCan
  rw [tripleSetGradient_congr h]

/-- The field norm bounds `u[·]` (it is the maximum of `u[·]` and the norm of the differences). -/
theorem u_le_landauFieldNorm (V : Cfg) (A : Forms) : u[A] ≤ landauFieldNorm V (fun _ => 1) A :=
  le_max_left _ _

/-- **The fixed point at the base point is the canonical one**: at `Ā`, `f` with `‖Ā‖ ≤ a₅`, `‖f‖ ≤ a₅/4`, every
fixed point `A` of `tripleFixedMapCan` with `‖A‖ ≤ a₅` is `tripleFcan`. -/
theorem tripleFcan_eq_of (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B) {Abar f : Space[hG,Z]}
    (hAbar : landauFieldNorm (V q₀) (fun _ => 1) Abar.val ≤ a₅)
    (hf : landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 4) :
    ∀ A : Space[hG,Z], landauFieldNorm (V q₀) (fun _ => 1) A.val ≤ a₅ →
      tripleFixedMapCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) Abar f A = A →
      tripleFcan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ Abar f = A := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  have hFP' := hFP
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP'
  obtain ⟨-, g, -, F, hF, -⟩ := hFP'
  obtain ⟨-, -, hFb, hFfix, hFuni, -⟩ := hF Abar f hAbar hf
  -- the map of the conclusions is `tripleFixedMapCan` on the ball `‖A‖ ≤ a₅`
  have hconv : ∀ A : Space[hG,Z], landauFieldNorm (V q₀) (fun _ => 1) A.val ≤ a₅ →
      -f + (op q₀).green (retainedTripleCompress hG Z (retainedTripleSetQuadraticOperator hG Z (V q₀)
          (retainedTripleSource (V q₀) (s q₀)) (op q₀) Abar.val)) -
        (op q₀).green (retainedTripleSetGradient hG Z (V q₀) (retainedTripleSource (V q₀) (s q₀)) (op q₀)
          (fun X => D (q₀, retainedTripleCompress hG Z X)) (A + Abar)) =
      tripleFixedMapCan hG Z (V q₀) (s q₀) (op q₀) a₃ Abar f A := by
    intro A hA
    refine tripleFixedMapCan_eq_of_germ (tripleDcan_germ_base hFP ?_)
    have h3 : ((A + Abar : Space[hG,Z]) : Forms) = A.val + Abar.val := rfl
    rw [retainedTripleCompress_self, h3]
    have h1 := u_le_landauFieldNorm (V q₀) (A.val + Abar.val)
    have h2 := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one) A.val Abar.val
    linarith only [h1, h2, hA, hAbar, h4, ha₅]
  have hFfix' : tripleFixedMapCan hG Z (V q₀) (s q₀) (op q₀) a₃ Abar f (F (q₀, Abar, f)) = F (q₀, Abar, f) := by
    exact (hconv _ hFb).symm.trans hFfix
  have huni : ∀ A : Space[hG,Z], landauFieldNorm (V q₀) (fun _ => 1) A.val ≤ a₅ →
      tripleFixedMapCan hG Z (V q₀) (s q₀) (op q₀) a₃ Abar f A = A → A = F (q₀, Abar, f) := by
    intro A hA hfix
    exact hFuni A hA ((hconv A hA).trans hfix)
  have hex : ∃ A : Space[hG,Z], landauFieldNorm (V q₀) (fun _ => 1) A.val ≤ a₅ ∧
      tripleFixedMapCan hG Z (V q₀) (s q₀) (op q₀) a₃ Abar f A = A := ⟨_, hFb, hFfix'⟩
  have hcan : tripleFcan hG Z (V q₀) (s q₀) (op q₀) a₃ a₅ Abar f = F (q₀, Abar, f) := by
    unfold tripleFcan
    rw [dif_pos hex]
    exact huni _ hex.choose_spec.1 hex.choose_spec.2
  exact fun A hA hfix => hcan.trans (huni A hA hfix).symm

/-- The layer norm is continuous. -/
theorem continuous_retainedTripleSetLayerNorm (w : Bp S → ℝ) :
    Continuous fun ν : Rows[Z] => retainedTripleSetLayerNorm Z w ν := by
  let g : retainedTripleSetRows Z → Rows[Z] → ℝ := fun c ν => retainedAverageLayerWeight S w (-1) c.val * ‖ν c‖
  have e : ∀ ν : Rows[Z], retainedTripleSetLayerNorm Z w ν = sSup {t | ∃ c, True ∧ t = g c ν} := by
    intro ν
    unfold retainedTripleSetLayerNorm
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, true_and, g]
  simp_rw [e]
  exact CoreLean.WalkFamilies.continuous_sSup_finite (Set.toFinite _) g
    (fun c => by
      have h : Continuous fun ν : Rows[Z] => ν c := continuous_apply c
      exact continuous_const.mul h.norm)

/-- The inverse of a configuration is continuous where the configuration is. -/
theorem continuousAt_cfg_inv {V : E → Cfg} {q₀ : E} {μ : Fin 4} {x : Fine}
    (hV : ContinuousAt (fun q => ((V q μ x : Matˣ) : Mat)) q₀) :
    ContinuousAt (fun q => (((V q μ x)⁻¹ : Matˣ) : Mat)) q₀ := by
  have e : ∀ q, (((V q μ x)⁻¹ : Matˣ) : Mat) = Ring.inverse ((V q μ x : Matˣ) : Mat) :=
    fun q => (Ring.inverse_unit _).symm
  simp_rw [e]
  exact (NormedRing.inverse_continuousAt (V q₀ μ x)).comp_of_eq hV rfl

/-- **The field norm is continuous along a family** whose configuration is continuous on every bond. -/
theorem continuousAt_landauFieldNorm {V : E → Cfg} {Y : E → Forms} {q₀ : E}
    (hV : ∀ μ x, ContinuousAt (fun q => ((V q μ x : Matˣ) : Mat)) q₀) (hY : ContinuousAt Y q₀) :
    ContinuousAt (fun q => landauFieldNorm (V q) (fun _ => 1) (Y q)) q₀ := by
  unfold landauFieldNorm
  refine continuous_max.continuousAt.comp (ContinuousAt.prodMk
    ((continuous_landauValueNorm (fun _ => 1) (-1)).continuousAt.comp hY)
    ((continuous_landauValueNorm (fun _ => 1) (-2)).continuousAt.comp ?_))
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun x => ?_
  have hY' : ∀ (ν : Fin 4) (z : Fine), ContinuousAt (fun q => Y q ν z) q₀ := fun ν z =>
    (continuous_apply z).continuousAt.comp ((continuous_apply ν).continuousAt.comp hY)
  show ContinuousAt (fun q => (aC S)⁻¹ • (Ad (V q i.1 x) (Y q i.2 (x + unit _ i.1)) - Y q i.2 x)) q₀
  unfold Ad
  exact ((((hV i.1 x).mul (hY' _ _)).mul (continuousAt_cfg_inv (hV i.1 x))).sub (hY' _ _)).const_smul ((aC S)⁻¹)

/-- **The canonical solution is analytic along a family with the conclusions of `prop:triple-set`** at every base
point near `q₀`: at `q` near `q₀` the canonical functions are those of the family at `q₀` (uniqueness at the base
point `q`, with the values of `D` in `𝔤^c` and `‖D‖ < a₃` near `q₀`, and the fixed point of the family inside the ball
of radius `a₅` at `q`), whose solution is analytic. The data `𝔄 = H₀ν(q₀)` and `f(q₀)` satisfy
`‖𝔄‖ < a₅`, `‖f‖ < a₅/4` and `2‖f‖ + C₇(γ‖𝔄‖ + ‖𝔄‖²) + ‖𝔄‖ < a₅`, so that the fixed point at `q₀` plus `𝔄` lies in
the ball of radius `a₅`. -/
theorem tripleSolCan_analyticAt
    (hFP : RetainedTripleSetFixedPointsAt hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇)
    (hFPev : ∀ᶠ q in 𝓝 q₀, ∃ Dq, RetainedTripleSetFixedPointsAtD hG Z q V s op β B θ γ c₄ κ κ' a₅ C₇ Dq)
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (hV : ∀ μ x, ContinuousAt (fun q => ((V q μ x : Matˣ) : Mat)) q₀)
    (hH₀ : ∀ ν, AnalyticAt ℂ (fun q => (op q).H₀ ν) q₀)
    {ν : E → Rows[Z]} {f : E → Space[hG,Z]} (hν : AnalyticAt ℂ ν q₀) (hf : AnalyticAt ℂ f q₀)
    (hνL : ∀ c, ν q₀ c ∈ G.lieC) (hνB : B * retainedTripleSetLayerNorm Z (fun _ => 1) (ν q₀) ≤ a₅)
    (hB₀ : landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ (ν q₀)).val < a₅)
    (hf₀ : landauFieldNorm (V q₀) (fun _ => 1) (f q₀).val < a₅ / 4)
    (hE : 2 * landauFieldNorm (V q₀) (fun _ => 1) (f q₀).val + C₇ * (γ * landauFieldNorm (V q₀) (fun _ => 1)
      ((op q₀).H₀ (ν q₀)).val + landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ (ν q₀)).val ^ 2) +
        landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ (ν q₀)).val < a₅) :
    AnalyticAt ℂ (fun q => tripleSolCan hG Z (V q) (s q) (op q) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅
      (ν q) (f q)) q₀ := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B with ha₃
  obtain ⟨D, hExtra, hFPD⟩ := hFP
  have hFPD' := hFPD
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFPD'
  obtain ⟨hcl, -, -, F, hF, -, hsol⟩ := hFPD'
  have hBan : AnalyticAt ℂ (fun q => (op q).H₀ (ν q)) q₀ := analyticAt_linearMap_apply hH₀ hν
  have hn0 : ∀ q (Y : Forms), 0 ≤ landauFieldNorm (V q) (fun _ => 1) Y :=
    fun q Y => landauFieldNorm_nonneg (V q) (fun _ => 1) (fun _ => zero_le_one) Y
  have hB0n : landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ (ν q₀)).val ≤ a₅ := hB₀.le
  have hf0n : landauFieldNorm (V q₀) (fun _ => 1) (f q₀).val ≤ a₅ / 4 := hf₀.le
  obtain ⟨-, -, -, -, -, hFan, hFev, hFsz, -, -⟩ := hF ((op q₀).H₀ (ν q₀)) (f q₀) hB0n hf0n
  obtain ⟨hsolan, -, -⟩ := hsol (ν q₀) (f q₀) hνL hνB hf0n
  -- the fixed point at `q₀` plus `H₀ν` lies in the ball of radius `a₅`
  have hFz : landauFieldNorm (V q₀) (fun _ => 1) (F (q₀, (op q₀).H₀ (ν q₀), f q₀)).val +
      landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ (ν q₀)).val < a₅ := by
    linarith only [hFsz, hE]
  have hx0 : 0 ≤ landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ (ν q₀)).val := hn0 _ _
  -- the point `A₀ = F + H₀ν` at `q₀` and the linearising step near it
  obtain ⟨Aq, hAqdef⟩ : ∃ Aq : E → Space[hG,Z], Aq = fun q => F (q, (op q).H₀ (ν q), f q) + (op q).H₀ (ν q) :=
    ⟨_, rfl⟩
  have hgpath : ContinuousAt (fun q => (q, (op q).H₀ (ν q), f q)) q₀ :=
    continuousAt_id.prodMk (hBan.continuousAt.prodMk hf.continuousAt)
  have hFc : ContinuousAt (fun q => F (q, (op q).H₀ (ν q), f q)) q₀ :=
    ContinuousAt.comp (f := fun q => (q, (op q).H₀ (ν q), f q)) hFan.continuousAt hgpath
  have hAq : ContinuousAt Aq q₀ := by rw [hAqdef]; exact hFc.add hBan.continuousAt
  have hA0n : landauFieldNorm (V q₀) (fun _ => 1) (Aq q₀).val < a₅ := by
    have h := landauFieldNorm_add_le (V q₀) (fun _ => 1) (fun _ => zero_le_one)
      (F (q₀, (op q₀).H₀ (ν q₀), f q₀)).val ((op q₀).H₀ (ν q₀)).val
    have e : (Aq q₀).val = (F (q₀, (op q₀).H₀ (ν q₀), f q₀)).val + ((op q₀).H₀ (ν q₀)).val := by
      rw [hAqdef]; rfl
    rw [e]
    linarith only [h, hFz]
  have hu0 : u[(Aq q₀).val] < a₃ :=
    (u_le_landauFieldNorm (V q₀) _).trans_lt (hA0n.trans (by linarith only [h4, ha₅]))
  obtain ⟨hDan, hDeq, -, -, -⟩ := hcl (Aq q₀) hu0.le
  obtain ⟨hDLie, hDnb⟩ := hExtra (Aq q₀) hu0.le
  have hnbev : ∀ᶠ z in 𝓝 (q₀, Aq q₀), retainedTripleSetLayerNorm Z (fun _ => 1) (D z) < a₃ :=
    ((continuous_retainedTripleSetLayerNorm (Z := Z) (fun _ => 1)).continuousAt.comp
      hDan.continuousAt).tendsto.eventually (gt_mem_nhds (hDnb.trans_lt hu0))
  have hcu : Continuous fun z : E × Space[hG,Z] => u[(z.2 : Space[hG,Z]).val] := by
    have h1 : Continuous fun z : E × Space[hG,Z] => (z.2 : Forms) := continuous_subtype_val.comp continuous_snd
    exact (continuous_landauValueNorm (ι := Fin 4) (fun _ => 1) (-1)).comp h1
  have huev : ∀ᶠ z in 𝓝 (q₀, Aq q₀), u[(z.2 : Space[hG,Z]).val] < a₃ :=
    hcu.continuousAt.eventually_lt continuousAt_const hu0
  have hFPz : ∀ᶠ z in 𝓝 (q₀, Aq q₀), ∃ Dq,
      RetainedTripleSetFixedPointsAtD hG Z z.1 V s op β B θ γ c₄ κ κ' a₅ C₇ Dq :=
    (continuousAt_fst (p := (q₀, Aq q₀))).tendsto.eventually
      (p := fun q => ∃ Dq, RetainedTripleSetFixedPointsAtD hG Z q V s op β B θ γ c₄ κ κ' a₅ C₇ Dq) hFPev
  have E0 : ∀ᶠ z in 𝓝 (q₀, Aq q₀), tripleDcan hG Z (V z.1) (op z.1) a₃ z.2 = D z := by
    filter_upwards [hDeq, hDLie, hnbev, huev, hFPz] with z h1 h2 h3 h4 h5
    obtain ⟨Dq, hq⟩ := h5
    exact tripleDcan_eq_of hq h4.le h2 h3.le h1
  have hΨ : Tendsto (fun p : E × Forms => (p.1, retainedTripleCompress hG Z p.2)) (𝓝 (q₀, (Aq q₀).val))
      (𝓝 (q₀, Aq q₀)) := by
    have hc : Continuous (fun p : E × Forms => (p.1, retainedTripleCompress hG Z p.2)) :=
      continuous_fst.prodMk ((LinearMap.continuous_of_finiteDimensional (retainedTripleCompress hG Z)).comp
        continuous_snd)
    convert hc.tendsto (q₀, (Aq q₀).val) using 2
    exact Prod.ext rfl (retainedTripleCompress_self hG Z (Aq q₀)).symm
  have E1 : ∀ᶠ p in 𝓝 (q₀, (Aq q₀).val), tripleDcan hG Z (V p.1) (op p.1) a₃ (retainedTripleCompress hG Z p.2) =
      D (p.1, retainedTripleCompress hG Z p.2) := hΨ.eventually E0
  have hpath : Tendsto (fun q => (q, (Aq q).val)) (𝓝 q₀) (𝓝 (q₀, (Aq q₀).val)) :=
    (continuousAt_id.prodMk (continuous_subtype_val.continuousAt.comp hAq)).tendsto
  have E1' : ∀ᶠ q in 𝓝 q₀, ∀ᶠ X in 𝓝 (Aq q).val,
      tripleDcan hG Z (V q) (op q) a₃ (retainedTripleCompress hG Z X) = D (q, retainedTripleCompress hG Z X) := by
    filter_upwards [hpath.eventually E1.eventually_nhds] with q hq
    exact ((continuous_const.prodMk continuous_id : Continuous fun X : Forms => (q, X)).tendsto
      (Aq q).val).eventually hq
  -- the sizes at the nearby base points
  have evB : ∀ᶠ q in 𝓝 q₀, landauFieldNorm (V q) (fun _ => 1) ((op q).H₀ (ν q)).val ≤ a₅ :=
    ((continuousAt_landauFieldNorm hV (continuous_subtype_val.continuousAt.comp hBan.continuousAt)).tendsto.eventually
      (gt_mem_nhds hB₀)).mono fun _ h => h.le
  have evf : ∀ᶠ q in 𝓝 q₀, landauFieldNorm (V q) (fun _ => 1) (f q).val ≤ a₅ / 4 :=
    ((continuousAt_landauFieldNorm hV (continuous_subtype_val.continuousAt.comp hf.continuousAt)).tendsto.eventually
      (gt_mem_nhds hf₀)).mono fun _ h => h.le
  have evF : ∀ᶠ q in 𝓝 q₀, landauFieldNorm (V q) (fun _ => 1) (F (q, (op q).H₀ (ν q), f q)).val ≤ a₅ :=
    ((continuousAt_landauFieldNorm hV (continuous_subtype_val.continuousAt.comp hFc)).tendsto.eventually
      (gt_mem_nhds (by linarith only [hFz, hx0] : landauFieldNorm (V q₀) (fun _ => 1)
        (F (q₀, (op q₀).H₀ (ν q₀), f q₀)).val < a₅))).mono fun _ h => h.le
  have evfix := hgpath.tendsto.eventually hFev
  -- the solution of the family is analytic, and near `q₀` it is the canonical one
  have hcomp := hsolan.comp (f := fun q => (q, ν q, f q)) (analyticAt_id.prod (hν.prod hf))
  refine hcomp.congr ?_
  filter_upwards [hFPev, E1', evB, evf, evF, evfix] with q hq hE hb hfq hFq hfix
  obtain ⟨Dq, hDq⟩ := hq
  have hAqq : Aq q = F (q, (op q).H₀ (ν q), f q) + (op q).H₀ (ν q) := by rw [hAqdef]
  have hgerm : (fun X => D (q, retainedTripleCompress hG Z X)) =ᶠ[𝓝 (F (q, (op q).H₀ (ν q), f q) +
      (op q).H₀ (ν q)).val] fun X => tripleDcan hG Z (V q) (op q) a₃ (retainedTripleCompress hG Z X) := by
    rw [← hAqq]; exact hE.mono fun X h => h.symm
  have hFcan : tripleFcan hG Z (V q) (s q) (op q) a₃ a₅ ((op q).H₀ (ν q)) (f q) = F (q, (op q).H₀ (ν q), f q) :=
    (tripleFcan_eq_of hDq ha₅ h4 hb hfq) _ hFq ((tripleFixedMapCan_eq_of_germ hgerm).symm.trans hfix)
  have hDc : tripleDcan hG Z (V q) (op q) a₃ (retainedTripleCompress hG Z (Aq q).val) =
      D (q, retainedTripleCompress hG Z (Aq q).val) := hE.self_of_nhds
  simp only [Function.comp_apply]
  unfold tripleSolCan
  dsimp only
  rw [hAqq] at hDc
  rw [hFcan, hDc]
