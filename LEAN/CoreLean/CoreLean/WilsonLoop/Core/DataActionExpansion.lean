module

public import CoreLean.P3B2
public import CoreLean.RetainedCriticalSliceDerivative
public import CoreLean.ZoneOrbit
public import CoreLean.WilsonLoop.Core.DataActionBracket
public import CoreLean.WilsonLoop.Core.DataActionGradient
public import CoreLean.WilsonLoop.Core.FirstFixedPoint
public import CoreLean.WilsonLoop.Core.RetainedSupportTrivial

/-!
# The expansion of the least action in the layer data

## Main statements

* `dataActionForm_eq_precision_sub` identifies the bracket of Core `eq:data-expansion`
  with the quadratic part of the retained functional on the Dirichlet lift.
* `dataAction_expansion` gives Core `lem:data-action`(iii) from the linearised path.
* `constraintField_of_vanishesOnNextBlocks` computes the constraint on all rows.
* `constraintField_next_layer_ne_zero` shows that the block condition cannot be dropped there.
* `DataActionSlices.expansionOn` gives the expansion on every layer of a support from the
  slices of its inner chart, which are constructed in `Core/DataActionSupport.lean`.

The proof of Core `lem:data-action`(iii) takes the constraint field of `e^{itδ} V₀` to be `t 𝔟`
on all rows. It cites the remark after `def:constraint-field`, which is correct but speaks of
the bonds of `Γ_j` only. A bond of `Γ_{j+1}` with an end outside `Ω_{j+1}` reads the bonds of
`Γ_j` in the block of that end, through `eq:block-mean-factor`, so its row need not vanish. We
exclude changes inside these blocks, a vacuous restriction on the top layer and so in
`lem:free-hessian`. The proof of `lem:box-shells-action` (around `eq:outer-hessian`) treats
these rows correctly: its `𝔟₁`, `𝔟₂` include the bonds with such an end.

## Implementation notes

We keep all rows, extending by zero from the inner domain. The full constraint operator
in the slice action uses *all* rows, so the proof of the quadratic identity uses both
the right inverse on the retained rows and vanishing off them. The Taylor orders use
upstream's `PotentialOrders.Order`, a norm estimate in a neighbourhood of zero.

## References

Core, `lem:data-action`(iii), `eq:data-expansion`, `thm:landau-operators`(iv),
`lem:functional`, `prop:potential`, `prop:fixed-points`, `lem:free-hessian`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceIndex SequenceAverages SequenceOperators
  BlockFormDirichlet PairConcrete ConcretePairing CompressedInverse SFBounds Filter WalkLocal
  RetainedUnit WilsonLoop PotentialOrders
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => (LBond S → Mat)
local notation "logM" => (fun W : Matˣ ↦ LogM (W : Mat))

/-- **The quadratic term on the lift** (Core `eq:data-expansion`). This holds also at
complex rows and a general second entry `J` of the operators. We need the inverses defining
`G₁` and `H₁`, but no bounds. -/
theorem dataActionForm_eq_precision_sub {J : Forms}
    (hK : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U J)))
    (hL : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG (ΩD := Ω) U (dirichletG1 hG Ω U J))))
    (hQ : SupportedAveragesLieC hG Ω U)
    (hΩ : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {μ : Rows} (hμ : ∀ c, μ c ∈ G.lieC) (hs : ∀ c ∉ retainedLayerBonds S Ω, μ c = 0) :
    dataActionForm hG Ω U J μ = pairForm1 (aC S) (dirichletH1 hG Ω U J μ)
      ((retainedFluctuationFinePrecision hG Ω U J - constraintOp S (fun _ ↦ True) logM U 1)
        (dirichletH1 hG Ω U J μ)) := by
  set H := dirichletH1 hG Ω U J μ
  have hp : piF1 hG (S.ef ⁻¹' Ω) H = H := P_cinv (piF1_idem hG _) _
  have hq : Qseq S (fun _ ↦ True) logM U H = μ := by
    funext c
    by_cases hc : c ∈ retainedLayerBonds S Ω
    · exact (dirichletH1_averages hK hL hQ μ ⟨c, hc⟩).trans
        (RelativeAverage.piProj_self hG (hμ c))
    rw [hs c hc]
    exact retained_landau_Qseq_zero_off_layer hG Ω hRM
      (retainedFluctuation_wideDom_of_isWide hΩ) U H hp c hc
  rw [dataActionForm, unit_first_term hG S Ω U J hK hL, LinearMap.sub_apply, map_sub]
  apply congrArg₂ (· - ·)
  · unfold retainedFluctuationFinePrecision
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hp, ← CriticalSequence.piF1_symm, hp]
  · rw [pairForm1_symm]
    change _ = pairForm1 (aC S)
      (QseqStar S (fun _ ↦ True) logM U
        (constraintMul S (retainedFunctionalData Ω U J) (Qseq S (fun _ ↦ True) logM U H))) H
    exact ((QseqStar_spec S _ _ _ _ H).trans (by rw [hq, pairLB_symm])).symm

local notation "Lie" => lieForms (n := SequenceAverages.N0 S) hG
local notation "J₀" => current (aC S) hG U

/-- Upstream's `Order f n` is Mathlib's `f(x) = O(‖x‖ⁿ)` at `0`. -/
theorem _root_.CoreLean.PotentialOrders.order_iff_isBigO {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {f : E → F} {n : ℕ} :
    Order f n ↔ f =O[𝓝 0] fun x ↦ ‖x‖ ^ n := by
  constructor
  · rintro ⟨C, r, -, hr, hf⟩
    refine .of_bound C (Metric.eventually_nhds_iff.mpr ⟨r, hr, fun x hx ↦ ?_⟩)
    simpa using hf x (by simpa using hx)
  · intro h
    obtain ⟨C, hC, hf⟩ := h.exists_pos
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hf.bound
    exact ⟨C, r, hC.le, hr, fun x hx ↦ by simpa using hball (by simpa using hx)⟩

/-- A continuous linear map keeps the order, `Order.clm` with the operator norm. -/
theorem _root_.CoreLean.PotentialOrders.Order.clm_comp {E F F' : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
    {f : E → F} {n : ℕ} (hf : Order f n) (L : F →L[ℂ] F') : Order (fun x ↦ L (f x)) n :=
  hf.clm L (norm_nonneg L) L.le_opNorm

/-- The potential and the nonlinear correction to the lift are of orders three and two
along the path (Core `prop:potential`, `eq:fixed-point-maps`). -/
private theorem correction_orders {a : ℝ} {f : Lie → ℂ} (ha : 0 < a)
    (hf : RetainedPotentialProperties hG a f) (F : Module.End ℂ Forms)
    {A : ℝ → Lie} (hA : Order A 1) :
    Order (fun t ↦ f (A t)) 3 ∧
      Order (fun t ↦ -F (retainedPotentialGradient hG f (A t))) 2 := by
  obtain ⟨C, r, hC, hr, h⟩ := hA
  simp only [pow_one] at h
  have han : AnalyticAt ℂ f 0 := by
    apply hf.1
    change landauValueNorm (S := S) (fun _ ↦ 1) (-1) (0 : Forms) < a
    rw [← retainedLinearisingFineScale_norm, map_zero, norm_zero]
    exact ha
  obtain ⟨h₀, h₁, h₂⟩ := hf.2.2.1
  have hv := order_three_of_jets han h₀ h₁ h₂
  let L := retainedPotentialGradientL (S := S) hG
  let T := LinearMap.toContinuousLinearMap (F : Forms →ₗ[ℂ] Forms)
  have hK := (((hv.fderiv_two han).clm_comp L).clm_comp T).neg.comp (g := A) hC hr h
  simp only [L, retainedPotentialGradientL_apply] at hK
  exact ⟨hv.comp hC hr h, hK⟩

omit [NeZero N] in
/-- The cross terms with the order-two correction are cubic. The precision here includes
the subtraction of the constraint operator. -/
private theorem quadratic_remainder (T : Module.End ℂ Forms) {A K : ℝ → Forms}
    (hA : Order A 1) (hK : Order K 2) (H : Forms) :
    Order (fun t ↦ (1 / 2 : ℂ) * (pairForm1 (aC S) (K t) (T (A t)) +
      pairForm1 (aC S) ((t : ℂ) • H) (T (K t)))) 3 := by
  let P := pairL (N := N) (n := SequenceAverages.N0 S) (aC S)
  let L := LinearMap.toContinuousLinearMap (T : Forms →ₗ[ℂ] Forms)
  let c := (1 / 2 : ℂ) • ContinuousLinearMap.id ℂ ℂ
  have hH : Order (fun t : ℝ ↦ (t : ℂ) • H) 1 := by
    refine ⟨‖H‖, 1, norm_nonneg _, one_pos, fun t _ ↦ ?_⟩
    rw [norm_smul, Complex.norm_real, pow_one, mul_comm]
  have h₁ := hK.bilin (hA.clm_comp L)
    (fun X Y ↦ P X Y) (norm_nonneg P) P.le_opNorm₂
  have h₂ := hH.bilin (hK.clm_comp L)
    (fun X Y ↦ P X Y) (norm_nonneg P) P.le_opNorm₂
  exact (h₁.add h₂).clm_comp c

variable (hG Ω U) in
/-- The input from the critical configuration and the first fixed point in the proof of
Core `lem:data-action`(iii). The path is the *linearised* field `A'_t`. Only a first-order
bound is required of it. The lift takes the actual constraint curve `b`, which may
have a quadratic term as in `eq:outer-hessian`. -/
structure DataActionSlice (φ : Rows → Forms) (δ : Rows) (b : ℝ → Rows) : Prop where
  /-- The inner Dirichlet domain is wide, as in `thm:support`. -/
  wide : S.IsWide Ω
  /-- The collar in `eq:separation` keeps the lift zero off the retained rows. -/
  separation : 2 * S.L ≤ S.R * S.L ^ S.mM
  /-- The inverses and identities of the Dirichlet operators at the physical current
  (`thm:landau-operators`). Their bounds would need the current off the support. -/
  operators : RetainedCriticalSupportedOperatorAlgebra hG Ω U
  /-- The averages of supported fields on the retained rows take values in `𝔤ᶜ`. -/
  average : SupportedAveragesLieC hG Ω U
  /-- The fluctuation propagator kills the current at a critical base (`thm:critical`(iii)). -/
  critical : retainedFluctuationCovariance hG Ω U J₀ J₀ = 0
  /-- The first equation of `eq:fixed-point-maps` and the reconstruction of `lem:functional`
  along the constraint curve, with the potential bounds of `prop:potential`. -/
  path : ∃ (a : ℝ) (D : Forms → retainedLayerBonds S Ω → Mat) (A : ℝ → Lie),
    let f (X : Lie) := retainedPotentialPi hG Ω U J₀ D X.val
    let F := retainedFluctuationCovariance hG Ω U J₀
    let H := dirichletH1 hG Ω U J₀
    0 < a ∧ RetainedFunctionalAtBackground hG Ω U J₀ a D ∧
    RetainedPotentialProperties hG a f ∧ Order A 1 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ),
      piF1 hG (S.ef ⁻¹' Ω) (A t).val = (A t).val ∧
      landauValueNorm (fun _ ↦ 1) (-1) (A t).val ≤ a ∧
      retainedFunctionalGauge hG Ω U (A t).val = 0 ∧
      (A t).val = -F J₀ - F (retainedPotentialGradient hG f (A t)) + H (b t) ∧
      φ (t • δ) = (A t).val - retainedLinearisingHpi hG Ω U J₀ (D (A t).val)

variable {W : Set (Site (SequenceAverages.N0 S))}
  {φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}

/-- The full-torus functional computes the supported action increment for a move confined
to the inner domain. This also covers variations on the zeroth layer. -/
private theorem dataAction_of_inner
    (hW : ∀ i j x, ¬PlaqIn W i j x → ∀ b ∈ supportPlaquetteLinks S i j x,
      b.2 ∉ bondsOf (S.ef ⁻¹' Ω) b.1)
    {X : Rows} (hp : piF1 hG (S.ef ⁻¹' Ω) (φ X) = φ X) :
    dataAction W U φ X = action (expMul (aC S) (φ X) U) - action U := by
  refine supportActionC_sub_of_eq_off _ _ fun i j x hi b hb ↦ ?_
  have h₀ : φ X b.1 b.2 = 0 := by
    rw [← hp]
    simp [piF1, hW i j x hi b hb]
  simp [expMul, h₀]

/-- **Expansion along a data line** (Core `lem:data-action`(iii), `eq:data-expansion`)
from the supported slice. The condition on the plaquettes says that every plaquette
meeting a bond of the inner domain lies in the physical support. -/
theorem dataAction_expansion {δ μ : Rows} {b : ℝ → Rows}
    (h : DataActionSlice hG Ω U φ δ b) (hb : ∀ᶠ t : ℝ in 𝓝 0, b t = t • μ)
    (hW : ∀ i j x, ¬PlaqIn W i j x → ∀ b ∈ supportPlaquetteLinks S i j x,
      b.2 ∉ bondsOf (S.ef ⁻¹' Ω) b.1)
    (hμ : ∀ c, μ c ∈ G.lieC) (hs : ∀ c ∉ retainedLayerBonds S Ω, μ c = 0) :
    Order (fun t : ℝ ↦ dataAction W U φ (t • δ) -
      ((t : ℂ) * pairForm1 (aC S) (dirichletH1 hG Ω U J₀ μ) J₀ +
        (t : ℂ) ^ 2 / 2 * dataActionForm hG Ω U J₀ μ)) 3 := by
  obtain ⟨a, D, A, ha, hf, hv, hA, hpath⟩ := h.path
  let f (X : Lie) := retainedPotentialPi hG Ω U J₀ D X.val
  let F := retainedFluctuationCovariance hG Ω U J₀
  let T := retainedFluctuationFinePrecision hG Ω U J₀
  let Qop := constraintOp S (fun _ ↦ True) logM U 1
  let H := dirichletH1 hG Ω U J₀ μ
  let K (t : ℝ) := -F (retainedPotentialGradient hG f (A t))
  let P := pairForm1 (N := N) (n := SequenceAverages.N0 S) (aC S)
  have hform := dataActionForm_eq_precision_sub (μ := μ) h.operators.fine
    h.operators.layer h.average h.wide h.separation hμ hs
  have hlin (t : ℝ) : P (K t) J₀ = 0 := by
    unfold K F P
    rw [map_neg, LinearMap.neg_apply, retainedFluctuationCovariance_symm hG Ω U J₀
      h.operators.units h.operators.fine h.operators.layer, h.critical, map_zero, neg_zero]
  obtain ⟨hV, hK⟩ := correction_orders ha hv F hA
  have hX : Order (fun t ↦ (A t).val) 1 := by
    obtain ⟨C, r, hc, hr, hA⟩ := hA
    exact ⟨C, r, hc, hr, hA⟩
  have hrem := (quadratic_remainder (T - Qop) hX hK H).add hV
  obtain ⟨C, r, hc, hr, hbound⟩ := hrem
  obtain ⟨s, hs₀, hball⟩ := Metric.mem_nhds_iff.mp (hpath.and hb)
  refine ⟨C, min r s, hc, lt_min hr hs₀, fun t ht ↦ ?_⟩
  obtain ⟨⟨hp, hn, hg, ht', hφ⟩, hbt⟩ :=
    hball (mem_ball_zero_iff.mpr (lt_min_iff.mp ht).2)
  have hφp : piF1 hG (S.ef ⁻¹' Ω) (φ (t • δ)) = φ (t • δ) := by
    rw [hφ, map_sub, hp, retainedDivergence_Hpi_supported]
  have hAt : (A t).val = K t + (t : ℂ) • H := by
    rw [ht', h.critical, neg_zero, zero_sub, hbt, ← Complex.coe_smul, map_smul]
  have hact := retainedCritical_slice_action_expansion_on_domain hG Ω U D hf (A t) hp hn hg
  dsimp only at hact ⊢
  rw [dataAction_of_inner hW hφp, hφ, hact, hform]
  apply le_trans _ (hbound t (lt_min_iff.mp ht).1)
  apply le_of_eq
  congr 1
  dsimp only
  have hkt := hlin t
  unfold P K f at hkt
  rw [hAt]
  simp only [K, H, f, T, Qop, LinearMap.sub_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, map_sub, smul_eq_mul, hkt]
  ring

/-! ### One layer of the physical support -/

omit [NeZero N] in
/-- Every plaquette touching the inner domain lies in the support, by the margin in
Core `thm:support`. -/
private theorem off_inner {Z : Set (Tor (ellT S.L S.mT))} {m R₁ : ℕ}
    (hΩ : Ω = retainedSupportInner S m R₁ Z)
    (i j : Fin 4) (x : Site (SequenceAverages.N0 S)) (hp : ¬PlaqIn (S.ef ⁻¹' Z) i j x)
    (b) (hb : b ∈ supportPlaquetteLinks S i j x) : b.2 ∉ bondsOf (S.ef ⁻¹' Ω) b.1 := by
  intro h
  have ha := a0_pos S
  have hdist : dist (S.ef b.2) (S.ef x) ≤ a0 S := by
    simp only [supportPlaquetteLinks, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact (dist_self _).le.trans ha.le
    · exact support_neighbor_dist S x i
    · exact support_neighbor_dist S x j
    · exact (dist_self _).le.trans ha.le
  have hb' : S.ef b.2 ∈ retainedSupportInner S m R₁ Z := hΩ ▸ h.1
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hb'
  obtain ⟨hc, hby⟩ := Set.mem_iUnion.mp hy
  have hmem (z) (hz : dist (S.ef z) (S.ef x) ≤ 2 * a0 S) : z ∈ S.ef ⁻¹' Z := by
    by_contra hn
    have hfar := hc.2.2 _ hby (S.ef z) hn
    have h₁ : (1 : ℝ) ≤ (S.L : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have hlarge : 21 * a0 S ≤ (21 + 5 * (R₁ : ℝ)) * ((S.L : ℝ) ^ m * a0 S) :=
      mul_le_mul (by simp) (le_mul_of_one_le_left ha.le h₁) ha.le (by positivity)
    rw [dist_comm (S.ef z)] at hz
    linarith only [hfar, hlarge, dist_triangle (S.ef b.2) (S.ef x) (S.ef z), hz, hdist, ha]
  apply hp
  refine ⟨hmem _ (by rw [dist_self]; positivity), hmem _ ?_, hmem _ ?_, hmem _ ?_⟩
  · linarith [support_neighbor_dist S x i]
  · linarith [support_neighbor_dist S x j]
  · refine (dist_triangle _ (S.ef (x + unit _ i)) _).trans ?_
    linarith [support_neighbor_dist S x i, support_neighbor_dist S (x + unit _ i) j]

/-- A direction of Core `lem:data-action`(iii). Both ends must belong to `Γ_j` and to
the inner domain. The row type `LBond` by itself only requires one end at the layer. -/
def IsDataActionDirection (G : GaugeGroup N) (Ω : Set (Tor (ellT S.L S.mT))) (j : ℕ)
    (δ : Rows) : Prop :=
  (∀ c, δ c ∈ G.lie) ∧ ∀ c, δ c ≠ 0 → c.scale = j ∧ c ∈ retainedLayerBonds S Ω ∧
    c.val.2.1 ∈ S.Γ j ∧ S.bend j c.val.2.1 c.val.2.2 ∈ S.Γ j

open RetainedGauge MultiscaleAverages AxialReference

/-- The direction vanishes on the layer bonds read by the endpoint factors of
the next layer (Core `eq:block-mean-factor`). At an interior endpoint the factor
is one, and off the layer the configuration is extended by one. -/
def VanishesOnNextBlocks (j : ℕ) (δ : Rows) : Prop :=
  ∀ c : LBond S, c.scale = j + 1 → ∀ y,
    y = c.val.2.1 ∨ y = S.bend (j + 1) c.val.2.1 c.val.2.2 → y ∉ S.Ω (j + 1) →
    let z := up (hS S) S.mT S.k j (crd S (j + 1) y)
    ∀ i x, Bm z (hS S) x → Bm z (hS S) (x + unit _ i) →
    ∀ h : IsLayerBond S (j, levelPoint S j x, i), δ ⟨_, h⟩ = 0

omit [NeZero N] in
/-- No endpoint of a higher layer reads the top layer. -/
theorem vanishesOnNextBlocks_top (δ : Rows) : VanishesOnNextBlocks S.k δ := by
  intro c hc
  exact (Nat.ne_of_lt (Nat.lt_succ_of_le c.2.1) hc).elim

/-- The first fixed-point path along inner data lines (Core `thm:critical`,
`lem:data-action`(iii)), with the principal reconstruction on the same chart.
The latter retains the complex constraint ball of `thm:background-field`, since
the real paths alone give no reconstruction on that ball. -/
def DataActionSlices (hG : G.LieInput) (Ccf : ℝ) : RetainedSupportInnerChartProperty hG :=
  fun T Ω U V D F r ↦
    RetainedSupportInnerPrincipalReconstruction hG Ccf T Ω U V D F r ∧
    ∀ δ, (∀ c, δ c ∈ G.lie) → (∀ c ∉ retainedLayerBonds T Ω, δ c = 0) →
      DataActionSlice hG Ω U (retainedSupportedComparisonSolution hG Ω U V D F) δ
        (fun t ↦ RetainedGauge.constraintField T .mean
          (retainedBackgroundMovedData V (t • δ)) V)

/-- Core `eq:data-expansion` along a single direction. -/
def HasDataActionExpansion (hG : G.LieInput) (W : Set (Site (SequenceAverages.N0 S)))
    (Ω : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (φ : Rows → Forms) (j : ℕ) (δ : Rows) : Prop :=
  let μ := (sp S.L S.k j)⁻¹ • δ
  let J := current (aC S) hG U
  Order (fun t : ℝ ↦ dataAction W U φ (t • δ) -
    ((t : ℂ) * pairForm1 (aC S) (dirichletH1 hG Ω U J μ) J +
      (t : ℂ) ^ 2 / 2 * dataActionForm hG Ω U J μ)) 3

/-- Core `lem:data-action`(iii) on a support with inner domain `Ω`. The condition
`VanishesOnNextBlocks` is not in the Core, whose proof overlooks that `eq:block-mean-factor`
can read the varied bonds at exterior endpoints of the next layer. We keep the
principal reconstruction so the chart also gives the complex-ball conclusion
of `RetainedVariationalProblemOnSupportAt.exists_dataAction`. -/
def DataActionExpansionOn (hG : G.LieInput) (R₁ : ℕ) (Ccf : ℝ) :
    RetainedSupportInnerChartProperty hG :=
  fun T Ω U V D F r ↦
    RetainedSupportInnerPrincipalReconstruction hG Ccf T Ω U V D F r ∧
    ∀ (Z : Set (Tor (ellT T.L T.mT))) (hΩ : T.IsWide Ω), Ω = retainedSupportInner T T.mM R₁ Z →
    ∀ j δ, IsDataActionDirection (S := T) G Ω j δ → VanishesOnNextBlocks j δ →
      HasDataActionExpansion hG (T.ef ⁻¹' Z) Ω U
        (retainedSupportMovedForm hG (T.ef ⁻¹' Z) Ω hΩ U V D F) j δ

/-- The constraint for a change in a single layer (Core `def:constraint-field`,
`lem:data-action`(iii)), away from the following layer. Only the following layer can
read the changed bonds through the block mean factors. -/
theorem constraintField_single_layer {j : ℕ} {X : Rows}
    (hX : ∀ c, c.scale ≠ j → X c = 0) (hx : ‖X‖ < Real.log 2)
    (V : LBond S → Matˣ) (c : LBond S) (hc : c.scale ≠ j + 1) :
    constraintField S .mean (retainedBackgroundMovedData V X) V c =
      (sp S.L S.k j)⁻¹ • X c := by
  have hm (y) : constraintFactor S .mean (retainedBackgroundMovedData V X) V c.scale y = 1 := by
    generalize c.scale = n at hc ⊢
    cases n with
    | zero => rfl
    | succ n =>
      have hl : layerConfig S (retainedBackgroundMovedData V X) n = layerConfig S V n := by
        apply layerConfig_congr_of_layer
        intro b hb
        simp [retainedBackgroundMovedData, hX b (by omega)]
      simp [constraintFactor, hl, expMeanLog, LogM_one]
  have hlog : ‖Complex.I • X c‖ < Real.log 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (norm_le_pi_norm X c).trans_lt hx
  rw [constraintField, hm, hm, inv_one, one_mul, mul_one, retainedBackgroundMovedData,
    mul_inv_cancel_right]
  dsimp only
  rw [expU_val, LogM_exp hlog]
  by_cases hj : c.scale = j
  · rw [← hj, ← Complex.coe_smul, Complex.ofReal_inv, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ Complex.I_ne_zero, mul_one]
    rfl
  · rw [hX c hj, smul_zero, smul_zero, smul_zero]

omit [NeZero N] in
open BlockPaths RelativeAverage in
open scoped Classical in
private theorem next_factor {j : ℕ} {δ : Rows} (c : LBond S) (ho : c.val.2.1 ∉ S.Ω (j + 1))
    (p : Pts (hS S)) (X : Mat) :
    ∀ {z v : Site (nn (hS S) S.mT S.k j)},
    z = up (hS S) S.mT S.k j (crd S (j + 1) c.val.2.1) →
    v = ofs z (offP (hS S) p) → z ≠ v →
    (∀ i u, (if h : IsLayerBond S (j, levelPoint S j u, i) then δ ⟨_, h⟩ else 0) =
      (if u = v then X else 0) - (if u + unit _ i = v then X else 0)) →
    j < S.k → ∀ t : ℝ, ‖-(Complex.I • (t • X))‖ < Real.log 2 →
    constraintFactor S .mean (retainedBackgroundMovedData 1 (t • δ)) 1 (j + 1)
      c.val.2.1 = expU (-(((S.L : ℂ) ^ 4)⁻¹ • (Complex.I • (t • X)))) := by
  rintro _ _ rfl rfl hz hgrad hj t ht
  set z := up (hS S) S.mT S.k j (crd S (j + 1) c.val.2.1)
  set v := ofs z (offP (hS S) p)
  let Y (t : ℝ) := Complex.I • (t • X)
  let g (u : Site (nn (hS S) S.mT S.k j)) : Matˣ := if u = v then expU (Y t) else 1
  have hbase : layerConfig S (1 : LBond S → Matˣ) j = oneC := by
    exact layerConfig_one S j
  have hmove : layerConfig S (retainedBackgroundMovedData 1 (t • δ)) j = oneC.gauge g := by
    funext i u
    trans expU (Complex.I • (t • (if h : IsLayerBond S (j, levelPoint S j u, i)
      then δ ⟨_, h⟩ else 0)))
    · by_cases h : IsLayerBond S (j, levelPoint S j u, i)
      · simp only [layerConfig, dite_eq_left h, retainedBackgroundMovedData]
        exact mul_one _
      · simp [layerConfig, h]
    rw [hgrad]
    simp only [Config.gauge, g, oneC, Y]
    split <;> split <;>
      simp only [sub_self, sub_zero, zero_sub, smul_zero, smul_neg,
        RetainedSmallField.expU_neg, CoreLean.expU_zero, mul_one, _root_.inv_one, one_mul,
        mul_inv_cancel]
  have hd : BlockTransportGaugeDomain .mean (oneC (N := N)) g z (hS S) :=
    ⟨fun A ↦ by simp [g, hz]; linarith [norm_nonneg A],
     fun x i ↦ by rw [WalkFamilies.expsG_oneC]; simp⟩
  simp only [constraintFactor, ite_eq_right ho, expMeanLog, hmove, hbase]
  have hg (x) := blockTransport_gauge .mean oneC g z (hS S) x hd
  unfold z at hg
  simp only [hg]
  simp only [blockTransport, trans_oneC, mul_one, _root_.inv_one]
  have hg₀ : g z = 1 := ite_eq_right hz
  unfold z at hg₀
  simp only [hg₀, one_mul]
  rw [Finset.sum_eq_single p]
  · have hp : ofs z (offP (hS S) p) = v := rfl
    unfold z at hp
    simp only [g, hp, ↓reduceIte, ← RetainedSmallField.expU_neg, expU_val]
    unfold Y
    rw [LogM_exp ht, smul_neg]
  · intro x _ hx
    have hv : ofs z (offP (hS S) x) ≠ v := fun h ↦
      hx (ofs_offP_injective hj (crd S (j + 1) c.val.2.1) h)
    unfold z at hv
    simp [g, hv, LogM_one]
  · simp

open BlockPaths RelativeAverage in
open scoped Classical in
/-- A row of the next layer can change with the data of one layer, contrary to a step in
the *proof* of Core `lem:data-action`(iii), where the constraint field of `e^{itδ} V₀` is `t 𝔟`
on all rows. (The remark after `def:constraint-field`, cited there, is correct: it speaks of
the bonds of `Γ_j`. The proof of `lem:box-shells-action`, around `eq:outer-hessian`, includes
the rows of the next layer.)

At the identity take the gradient of a potential supported at one noncentral site of
the exterior block. Its transports change only there, so the mean logarithm
has a single nonzero summand. The next row changes even for arbitrarily small
real moves. The gradient hypothesis uses extension by zero off the layer.

An instance, which is not built in Lean: take `L = 5`, `k = 1`, the full support and the
cube `Ω₁ = [-12.5,12.5]⁴` on a torus
of period `2 · 5⁵`, with the bond from `-13 e₀` to `-12 e₀`. The vertex
`v = -13 e₀ + e₁/5` lies in the exterior block with all its neighbours in `Γ₀`,
so one can take the gradient of a scalar potential there for `U(1)`. -/
theorem constraintField_next_layer_ne_zero {j : ℕ} {δ : Rows}
    (hδ : ∀ c, c.scale ≠ j → δ c = 0) (c : LBond S) (hc : c.scale = j + 1)
    (ho : c.val.2.1 ∉ S.Ω (j + 1)) (hi : S.bend (j + 1) c.val.2.1 c.val.2.2 ∈ S.Ω (j + 1))
    (p : Pts (hS S)) {X : Mat} (hX : X ≠ 0) :
    ∀ {z v : Site (nn (hS S) S.mT S.k j)},
    z = up (hS S) S.mT S.k j (crd S (j + 1) c.val.2.1) →
    v = ofs z (offP (hS S) p) → z ≠ v →
    (∀ i u, (if h : IsLayerBond S (j, levelPoint S j u, i) then δ ⟨_, h⟩ else 0) =
      (if u = v then X else 0) - (if u + unit _ i = v then X else 0)) →
    ∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 →
      constraintField S .mean (retainedBackgroundMovedData 1 (t • δ)) 1 c ≠ 0 := by
  intro z v hcentre hsite hz hgrad
  let a := ((S.L : ℂ) ^ 4)⁻¹
  have hsmall (A : Mat) : ∀ᶠ t : ℝ in 𝓝 0, ‖t • A‖ < Real.log 2 := by
    have hf : ContinuousAt (fun t : ℝ ↦ ‖t • A‖) 0 := by fun_prop
    exact hf.eventually (gt_mem_nhds (by simpa using Real.log_pos (by norm_num :
      (1 : ℝ) < 2)))
  filter_upwards [hsmall (-(Complex.I • X)), hsmall (a • Complex.I • X)] with t ht ha
  intro ht₀
  rw [smul_neg, smul_comm t Complex.I] at ht
  rw [smul_comm t a, smul_comm t Complex.I] at ha
  have hm := next_factor c ho p X hcentre hsite hz hgrad (show j < S.k by
    have : c.scale ≤ S.k := c.2.1
    omega) t ht
  have hzero : δ c = 0 := hδ c (by omega)
  have hmov : retainedBackgroundMovedData 1 (t • δ) c = 1 := by
    change expU (Complex.I • (t • δ c)) * (1 : Matˣ) = 1
    rw [hzero, smul_zero, smul_zero, CoreLean.expU_zero, mul_one]
  rw [constraintField, hc, hm, hmov]
  change _ • LogM (((_ : Matˣ) * _ * _ * (1 : Matˣ)⁻¹ : Matˣ) : Mat) ≠ 0
  simp only [constraintFactor, ite_eq_left hi, RetainedSmallField.expU_neg, inv_inv,
    _root_.inv_one, mul_one, expU_val]
  rw [LogM_exp ha]
  exact smul_ne_zero (inv_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr c.ac_pos.ne'))) (smul_ne_zero
      (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr S.Lpos.ne')))
      (smul_ne_zero Complex.I_ne_zero (smul_ne_zero ht₀ hX)))

/-- With no variation in exterior endpoint blocks the constraint is linear on
every row, including the next layer (Core `eq:constraint-field`). -/
theorem constraintField_of_vanishesOnNextBlocks {j : ℕ} {δ : Rows}
    (hδ : ∀ c, c.scale ≠ j → δ c = 0) (hb : VanishesOnNextBlocks j δ) (V : LBond S → Matˣ) :
    ∀ᶠ t : ℝ in 𝓝 0, constraintField S .mean (retainedBackgroundMovedData V (t • δ)) V =
      t • ((sp S.L S.k j)⁻¹ • δ) := by
  have ht : ContinuousAt (fun t : ℝ ↦ ‖t • δ‖) 0 := by fun_prop
  filter_upwards [ht.eventually (gt_mem_nhds (a := Real.log 2)
    (by simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)))] with t hsmall
  have hs (c : LBond S) (hc : c.scale ≠ j) : (t • δ) c = 0 := by
    simp [hδ c hc]
  rw [smul_comm]
  funext c
  by_cases hc : c.scale = j + 1
  · have hsize := RetainedInteriorAveragesStep.level_size S
      (show j < S.k from by have : c.scale ≤ S.k := c.2.1; omega)
    have hm (y) (hy : y = c.val.2.1 ∨ y = S.bend (j + 1) c.val.2.1 c.val.2.2) :
        constraintFactor S .mean (retainedBackgroundMovedData V (t • δ)) V (j + 1) y = 1 := by
      by_cases hi : y ∈ S.Ω (j + 1)
      · simp [constraintFactor, hi]
      let z := up (hS S) S.mT S.k j (crd S (j + 1) y)
      have hl (x) : blockTransport .mean (layerConfig S (retainedBackgroundMovedData V
          (t • δ)) j) z (hS S) x = blockTransport .mean (layerConfig S V j) z (hS S) x := by
        refine blockTransport_congr_on_block _ (by omega) ?_ x
        intro i u hu hv
        simp only [layerConfig]
        split
        · next h =>
            have hz : (t • δ) ⟨_, h⟩ = 0 := by
              change t • δ ⟨_, h⟩ = 0
              rw [hb c hc y hy hi i u hu hv h, smul_zero]
            change expU (Complex.I • (t • δ) ⟨_, h⟩) * V ⟨_, h⟩ = V ⟨_, h⟩
            rw [hz, smul_zero, CoreLean.expU_zero, one_mul]
        · rfl
      unfold z at hl
      simp only [constraintFactor, ite_eq_right hi, hl, mul_inv_cancel]
      simp [expMeanLog, LogM_one]
    rw [constraintField, hc, hm _ (.inl rfl), hm _ (.inr rfl), Pi.smul_apply,
      retainedBackgroundMovedData, hs c (by omega)]
    simp [LogM_one]
  · exact constraintField_single_layer hs hsmall V c hc

/-- Core `eq:constraint-field` on the last layer, as used in the minimal sequence in
`lem:free-hessian`. Here there is no following layer. -/
theorem constraintField_top_layer {δ : Rows} (hδ : ∀ c, c.scale ≠ S.k → δ c = 0)
    (V : LBond S → Matˣ) :
    ∀ᶠ t : ℝ in 𝓝 0, constraintField S .mean (retainedBackgroundMovedData V (t • δ)) V =
      t • ((sp S.L S.k S.k)⁻¹ • δ) :=
  constraintField_of_vanishesOnNextBlocks hδ (vanishesOnNextBlocks_top δ) V

/-- Transfer the expansion from the inner chart to the supported move. On an inner
line the explicit exterior part vanishes identically (Core `thm:support`). -/
theorem DataActionSlices.expansionOn {Ccf : ℝ} {V : LBond S → Matˣ}
    {D : Forms → retainedLayerBonds S Ω → Mat} {F : Lie → Forms} {r : ℝ}
    (h : DataActionSlices hG Ccf S Ω U V D F r) (R₁ : ℕ) :
    DataActionExpansionOn hG R₁ Ccf S Ω U V D F r := by
  refine ⟨h.1, ?_⟩
  intro Z hΩ he j δ hδ hb
  unfold HasDataActionExpansion
  intro μ J
  let W := S.ef ⁻¹' Z
  let φ := retainedSupportMovedForm hG W Ω hΩ U V D F
  have hzero (c) (hc : c ∉ retainedLayerBonds S Ω) : δ c = 0 :=
    by_contra fun hn ↦ hc (hδ.2 c hn).2.1
  have hμ (c) : μ c ∈ G.lieC := by
    rw [show μ = (sp S.L S.k j)⁻¹ • δ from rfl, Pi.smul_apply, ← Complex.coe_smul]
    exact G.ofReal_smul_mem_lieC (GaugeGroup.lie_subset_lieC (hδ.1 c)) _
  have hs (c) (hc : c ∉ retainedLayerBonds S Ω) : μ c = 0 := by
    simp [μ, hzero c hc]
  have heq (t : ℝ) : φ (t • δ) = retainedSupportedComparisonSolution hG Ω U V D F (t • δ) :=
    retained_support_moved_form_of_inner_data hG W Ω hΩ U V D F _ fun c hc ↦ by
      simp [hzero c hc.2]
  unfold φ W at heq
  simp only [dataAction, heq]
  have hlayer (c : LBond S) (hc : c.scale ≠ j) : δ c = 0 :=
    by_contra fun hn ↦ hc (hδ.2 c hn).1
  exact dataAction_expansion (h.2 δ hδ.1 hzero)
    (constraintField_of_vanishesOnNextBlocks hlayer hb V) (off_inner he) hμ hs

end CoreLean.RetainedVariational
