import CoreLean.RetainedNestedDirichlet
import CoreLean.RetainedSupportStencils

/-! Independence of the constrained retained operators from the continuation. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths
  SFBounds PairConcrete CompressedInverse ConcretePairing BlockFormDirichlet RetainedVariational
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Ω "]" => (retainedLayerBonds S Ω → Mat)
local notation "Space[" hG "," Ω "]" => retainedTripleFineSpace hG Ω
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "D[" Ω "]" => S.ef ⁻¹' Ω
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" V "]" => Qseq S (fun _ => True) logM V

/-- The retained bonds belonging to any plaquette with a bond outside
the Dirichlet domain, as in the continuation-independence lemma. -/
def retainedContinuationBoundary (Ω : Set Torus) : Set (Fin 4 × Fine) :=
  {b | b.2 ∈ bondsOf (D[Ω]) b.1 ∧
    ∃ i j : Fin 4, i ≠ j ∧ ∃ x : Fine,
      b ∈ supportPlaquetteLinks S i j x ∧ ¬ PlaqIn (D[Ω]) i j x}

/-- Zero-extended fine fields supported on precisely the possible
boundary dependence. -/
def RetainedContinuationBoundarySupport (Ω : Set Torus) (A : Forms) : Prop :=
  ∀ i x, (i, x) ∉ retainedContinuationBoundary Ω → A i x = 0

/-- The field norm of the Dirichlet domain. A forward difference at a
site of the domain uses the physical zero-extended form across its
boundary; the derivative component is set to zero at exterior sites. -/
def retainedDirichletFieldNorm (Ω : Set Torus) (V : Cfg) (A : Forms) : ℝ :=
  max (landauValueNorm (fun _ => 1) (-1) A)
    (landauValueNorm (fun _ => 1) (-2) (fun i : Fin 4 × Fin 4 =>
      (D[Ω]).indicator (Dfw (aC S) V i.1 (A i.2))))

/-- The corrected first Green with its retained layer response removed. -/
def retainedContinuationFirstGreen (hG : G.LieInput) (Ω : Set Torus) (V : Cfg) (J : Forms) :
    Module.End ℂ Forms :=
  let F := dirichletG1 hG Ω V J
  F - dirichletH1 hG Ω V J ∘ₗ Q[V] ∘ₗ F

/-- Existence of the operators read by the comparison, including
the first correction with its quadratic part. -/
def RetainedContinuationPairData (hG : G.LieInput) (Ω : Set Torus) (V : Cfg) (J : Forms) : Prop :=
  RetainedNestedDirichletPairData hG Ω V J ∧
  IsUnit (ckern (piF1 hG (D[Ω])) (dirichletG1Operator hG Ω V J)) ∧
  IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
    (retainedLayerGreenKernel hG (ΩD := Ω) V (dirichletG1 hG Ω V J)))

/-- Clause (i) for the actual inverses, projections, lifts and
projected Green operators. -/
def RetainedContinuationOperatorsAt (hG : G.LieInput) (Ω : Set Torus)
    (V V' : Cfg) (J J' : Forms) : Prop :=
  Q[V] = Q[V'] ∧
  Gp S hG (fun _ => True) logM V 1 (D[Ω]) = Gp S hG (fun _ => True) logM V' 1 (D[Ω]) ∧
  RsD S hG (fun _ => True) logM V 1 (D[Ω]) = RsD S hG (fun _ => True) logM V' 1 (D[Ω]) ∧
  PsD S hG (fun _ => True) logM V 1 (D[Ω]) = PsD S hG (fun _ => True) logM V' 1 (D[Ω]) ∧
  dirichletHpi hG Ω V J = dirichletHpi hG Ω V' J' ∧
  dirichletH0 hG Ω V = dirichletH0 hG Ω V' ∧
  dirichletH1 hG Ω V J = dirichletH1 hG Ω V' J' ∧
  retainedSecondProjectedGreen hG Ω V J = retainedSecondProjectedGreen hG Ω V' J' ∧
  retainedContinuationFirstGreen hG Ω V J = retainedContinuationFirstGreen hG Ω V' J' ∧
  dirichletDelta2 hG Ω V J = dirichletDelta2 hG Ω V' J' ∧
  retainedSecondProjectedGreen hG Ω V J J = retainedSecondProjectedGreen hG Ω V' J' J'

private def continuationTransform (hG : G.LieInput) (Ω : Set Torus) (V : Cfg) (J : Forms)
    (C : Forms → Rows[Ω]) (A : Forms) : Forms :=
  A - retainedLinearisingHpi hG Ω V J (C A)

private def continuationGradient (hG : G.LieInput) (Ω : Set Torus) (V : Cfg) (J : Forms)
    (C : Forms → Rows[Ω]) (A : Forms) : Forms :=
  piF1 hG (D[Ω]) (retainedPotentialGradient hG
    (fun X => retainedPotential hG Ω V J C X.val) (retainedLieProjection hG A))

/-- The unchanged linearising maps and the boundary dependence of the
gradient in clause (ii). -/
def RetainedContinuationLinearisingAt (hG : G.LieInput) (Ω : Set Torus)
    (V V' : Cfg) (J J' : Forms) (r₃ : ℝ) (C C' : Forms → Rows[Ω]) : Prop :=
  ∀ A : Forms, piF1 hG (D[Ω]) A = A → landauValueNorm (fun _ => 1) (-1) A ≤ r₃ →
    C A = C' A ∧ continuationTransform hG Ω V J C A = continuationTransform hG Ω V' J' C' A ∧
    RetainedContinuationBoundarySupport Ω
      (continuationGradient hG Ω V J C A - continuationGradient hG Ω V' J' C' A)

/-- The equation and uniqueness from the physical triple proposition,
on the ball with the Dirichlet field norm. -/
def RetainedContinuationFixedPointData (hG : G.LieInput) (Ω : Set Torus)
    (V : Cfg) (J : Forms) (a₅ : ℝ) (C : Forms → Rows[Ω]) (F : Forms → Forms → Forms) : Prop :=
  let P := piF1 hG (D[Ω])
  let n := retainedDirichletFieldNorm Ω V
  ∀ B f : Forms, P B = B → P f = f → n B ≤ a₅ → n f ≤ a₅ / 4 →
    P (F B f) = F B f ∧ n (F B f) ≤ a₅ ∧
    retainedNestedDirichletFixedMap hG Ω V J C B f (F B f) = F B f ∧
    ∀ A : Forms, P A = A → n A ≤ a₅ →
      retainedNestedDirichletFixedMap hG Ω V J C B f A = A → A = F B f

private def continuationSolution (hG : G.LieInput) (Ω : Set Torus) (V : Cfg) (J : Forms)
    (C : Forms → Rows[Ω]) (F : Forms → Forms → Forms) (μ : LBond S → Mat) (f : Forms) : Forms :=
  let B := dirichletH0 hG Ω V μ
  continuationTransform hG Ω V J C (F B f + B)

/-- The original fixed point of Phi zero and its physical uniqueness
on the ball in the two-fixed-point proposition. -/
def RetainedContinuationOriginalFixedPointData (hG : G.LieInput) (Ω : Set Torus)
    (V : Cfg) (J : Forms) (a₄ : ℝ) (C : Forms → Rows[Ω]) (F : Forms → Forms) : Prop :=
  let P := piF1 hG (D[Ω])
  let n := retainedDirichletFieldNorm Ω V
  let f := retainedSecondProjectedGreen hG Ω V J J
  ∀ B : Forms, P B = B → n B ≤ a₄ →
    P (F B) = F B ∧ n (F B) ≤ a₄ ∧
    retainedNestedDirichletFixedMap hG Ω V J C B f (F B) = F B ∧
    ∀ A : Forms, P A = A → n A ≤ a₄ →
      retainedNestedDirichletFixedMap hG Ω V J C B f A = A → A = F B

/-- The physical continuation-independence lemma, including the
triple solutions and the original background solution. -/
def RetainedContinuationIndependenceTheorem (hG : G.LieInput) : Prop :=
  ∀ Ω : Set Torus, Ω ≠ Set.univ → S.IsWide Ω →
    2 ≤ S.mM → 2 * S.L ≤ S.R * S.L^S.mM →
  ∀ (V V' : Cfg) (J J' : Forms),
    (∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x) →
    (∀ i x, x ∈ bondsOf (D[Ω]) i → (i, x) ∉ retainedContinuationBoundary Ω → J i x = J' i x) →
    RetainedContinuationPairData hG Ω V J → RetainedContinuationPairData hG Ω V' J' →
    RetainedContinuationOperatorsAt hG Ω V V' J J' ∧
  ∀ (B θ c₄ κ κ' : ℝ) (C C' : Forms → Rows[Ω]),
    let r₃ := retainedLinearisingRadius S.L c₄ κ κ' B
    let P := piF1 hG (D[Ω])
    let n := retainedDirichletFieldNorm Ω V
    let f₀ := retainedSecondProjectedGreen hG Ω V J J
    let f₀' := retainedSecondProjectedGreen hG Ω V' J' J'
    0 < r₃ →
    RetainedLinearisingPairAt Ω V (retainedLinearisingHpi hG Ω V J) B θ c₄ κ κ' C →
    RetainedLinearisingPairAt Ω V' (retainedLinearisingHpi hG Ω V' J') B θ c₄ κ κ' C' →
    RetainedContinuationLinearisingAt hG Ω V V' J J' r₃ C C' ∧
    (∀ (a₅ : ℝ) (F F' : Forms → Forms → Forms), 0 < a₅ → 2 * a₅ ≤ r₃ →
      RetainedContinuationFixedPointData hG Ω V J a₅ C F →
      RetainedContinuationFixedPointData hG Ω V' J' a₅ C' F' →
      (∀ A f : Forms, P A = A → P f = f → n A ≤ a₅ → n f ≤ a₅ / 4 → F A f = F' A f) ∧
      (∀ (μ : LBond S → Mat) (f : Forms), P f = f →
        n (dirichletH0 hG Ω V μ) ≤ a₅ → n f ≤ a₅ / 4 →
        continuationSolution hG Ω V J C F μ f = continuationSolution hG Ω V' J' C' F' μ f) ∧
      ∀ μ : LBond S → Mat, n (dirichletH0 hG Ω V μ) ≤ a₅ → n f₀ ≤ a₅ / 4 →
        continuationSolution hG Ω V J C F μ f₀ = continuationSolution hG Ω V' J' C' F' μ f₀') ∧
    ∀ (a₄ : ℝ) (F F' : Forms → Forms), 0 < a₄ → 2 * a₄ ≤ r₃ →
      RetainedContinuationOriginalFixedPointData hG Ω V J a₄ C F →
      RetainedContinuationOriginalFixedPointData hG Ω V' J' a₄ C' F' →
      ∀ μ : LBond S → Mat, n (dirichletH0 hG Ω V μ) ≤ a₄ →
        continuationSolution hG Ω V J C (fun A _ => F A) μ f₀ =
          continuationSolution hG Ω V' J' C' (fun A _ => F' A) μ f₀'

omit [NeZero N] in
private theorem continuation_support_collar (Ω : Set Torus) (hWide : S.IsWide Ω) :
    SupportCollar S (D[Ω]) :=
  fun x y hy hdist => retained_nested_wide_margin Ω hWide y hy (S.ef x) hdist

omit [NeZero N] in
private theorem continuation_boundary_off_active (Ω : Set Torus) (hWide : S.IsWide Ω)
    (i : Fin 4) (x : Fine) (hx : (i, x) ∈ retainedContinuationBoundary Ω) :
    (i, x) ∉ supportInteriorBonds S := by
  obtain ⟨_, k, l, _, y, hy, hout⟩ := hx
  exact supportPlaquetteLinks_off_active S (continuation_support_collar Ω hWide) k l y hout _ hy

omit [NeZero N] in
private theorem continuation_exterior_off_active (Ω : Set Torus) (hWide : S.IsWide Ω)
    (i : Fin 4) (x : Fine) (hx : x ∉ bondsOf (D[Ω]) i) :
    (i, x) ∉ supportInteriorBonds S :=
  retained_nested_outside_scale_zero Ω (retained_landau_wide_domain_conditions Ω hWide).1 i x hx

omit [NeZero N] in
private theorem continuation_bad_bond_off_active (Ω : Set Torus) (hWide : S.IsWide Ω)
    (i : Fin 4) (x : Fine)
    (hx : ¬ (x ∈ bondsOf (D[Ω]) i ∧ (i, x) ∉ retainedContinuationBoundary Ω)) :
    (i, x) ∉ supportInteriorBonds S := by
  by_cases he : (i, x) ∈ retainedContinuationBoundary Ω
  · exact continuation_boundary_off_active Ω hWide i x he
  · exact continuation_exterior_off_active Ω hWide i x (fun hd => hx ⟨hd, he⟩)

/-- A boundary bond has the identity row with the two retained endpoints. -/
def retainedContinuationBoundaryRow (Ω : Set Torus) (hWide : S.IsWide Ω)
    (i : Fin 4) (x : Fine) (hx : (i, x) ∈ retainedContinuationBoundary Ω) :
    retainedLayerBonds S Ω := by
  let c := supportZeroBond S i x (continuation_boundary_off_active Ω hWide i x hx)
  refine ⟨c, ?_⟩
  change S.ef x ∈ Ω ∧ S.bend 0 (S.ef x) i ∈ Ω
  rw [← ef_add_unit]
  exact hx.1

private theorem continuation_boundary_row_average (Ω : Set Torus) (hWide : S.IsWide Ω)
    (V : Cfg) (A : Forms) (i : Fin 4) (x : Fine)
    (hx : (i, x) ∈ retainedContinuationBoundary Ω) :
    Q[V] A (retainedContinuationBoundaryRow Ω hWide i x hx).val = A i x :=
  support_Qseq_exterior S V A i x (continuation_boundary_off_active Ω hWide i x hx)

omit [NeZero N] in
private theorem continuation_layer_single_pair (Ω : Set Torus) (c : retainedLayerBonds S Ω)
    (Z : Mat) (ν : LBond S → Mat) :
    pairLB S N (extendLayerData S (Pi.single c Z)) ν =
      ((c.val.ac ^ 4 : ℝ) : ℂ) * ntr (Z * ν c.val) := by
  rw [extendLayerData_pair, Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb]
    simp [ntr]

private theorem continuation_boundary_adjoint_single (Ω : Set Torus) (hWide : S.IsWide Ω)
    (V : Cfg) (i : Fin 4) (x : Fine) (hx : (i, x) ∈ retainedContinuationBoundary Ω) (Z : Mat) :
    QseqStar S (fun _ => True) logM V
      (extendLayerData S (Pi.single (retainedContinuationBoundaryRow Ω hWide i x hx) Z)) =
      single1 i x Z := by
  classical
  let c := retainedContinuationBoundaryRow Ω hWide i x hx
  have hScale : c.val.ac = a0 S := by
    change sp S.L S.k 0 = a0 S
    simp only [sp, pow_zero, one_mul]
  apply sub_eq_zero.mp
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro A
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, QseqStar_spec, pairForm1_apply, pair1_single1]
  change pairLB S N (extendLayerData S (Pi.single c Z)) (Q[V] A) = _
  rw [continuation_layer_single_pair, hScale, Complex.ofReal_pow]
  exact congrArg (fun X : Mat => (aC S)^4 * ntr (Z * X))
    (continuation_boundary_row_average Ω hWide V A i x hx)

/-- A physical fine source on the boundary is the transpose of
the zero-extended data of its scale-zero rows. -/
theorem retained_continuation_boundary_adjoint (hG : G.LieInput) (Ω : Set Torus) (hWide : S.IsWide Ω)
    (V : Cfg) (g : Forms) (hg : piF1 hG (D[Ω]) g = g)
    (hBoundary : RetainedContinuationBoundarySupport Ω g) :
    ∃ ν : Rows[Ω], (∀ c, ν c ∈ G.lieC) ∧
      QseqStar S (fun _ => True) logM V (extendLayerData S ν) = g := by
  classical
  let ν₀ (i : Fin 4) (x : Fine) : Rows[Ω] :=
    if hx : (i, x) ∈ retainedContinuationBoundary Ω then
      Pi.single (retainedContinuationBoundaryRow Ω hWide i x hx) (g i x) else 0
  let ν : Rows[Ω] := ∑ i, ∑ x, ν₀ i x
  let R := QseqStar S (fun _ => True) logM V ∘ₗ retainedLayerExtendL Ω
  have hLie (i : Fin 4) (x : Fine) : g i x ∈ G.lieC := hg ▸ QLieC.piF1_mem hG (D[Ω]) g i x
  have hν (c : retainedLayerBonds S Ω) : ν c ∈ G.lieC := by
    change (∑ i, ∑ x, ν₀ i x) c ∈ GaugeGroup.lieCSubmodule hG
    rw [Finset.sum_apply]
    refine (GaugeGroup.lieCSubmodule hG).sum_mem fun i _ => ?_
    rw [Finset.sum_apply]
    refine (GaugeGroup.lieCSubmodule hG).sum_mem fun x _ => ?_
    by_cases hx : (i, x) ∈ retainedContinuationBoundary Ω
    · rw [show ν₀ i x = Pi.single (retainedContinuationBoundaryRow Ω hWide i x hx) (g i x)
        by simp only [ν₀, dite_eq_left hx]]
      by_cases hc : c = retainedContinuationBoundaryRow Ω hWide i x hx
      · rw [hc, Pi.single_eq_same]
        exact hLie i x
      · rw [Pi.single_eq_of_ne hc]
        exact (GaugeGroup.lieCSubmodule hG).zero_mem
    · simp only [ν₀, dite_eq_right hx, Pi.zero_apply]
      exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hR (i : Fin 4) (x : Fine) : R (ν₀ i x) = single1 i x (g i x) := by
    by_cases hx : (i, x) ∈ retainedContinuationBoundary Ω
    · simp only [R, ν₀, dite_eq_left hx, LinearMap.comp_apply, retainedLayerExtendL_eq]
      exact continuation_boundary_adjoint_single Ω hWide V i x hx (g i x)
    · simp only [ν₀, dite_eq_right hx, map_zero, hBoundary i x hx, single1, Pi.single_zero]
  refine ⟨ν, hν, ?_⟩
  have hRν : R ν = g := by
    dsimp only [ν]
    simp_rw [map_sum, hR]
    exact (form1_eq_sum g).symm
  simpa only [R, LinearMap.comp_apply, retainedLayerExtendL_eq] using hRν

/-- A field with zero retained average vanishes on boundary bonds. -/
theorem retained_continuation_boundary_of_zero_average (Ω : Set Torus) (hWide : S.IsWide Ω)
    (V : Cfg) (A : Forms) (hA : ∀ c : retainedLayerBonds S Ω, Q[V] A c.val = 0)
    (i : Fin 4) (x : Fine) (hx : (i, x) ∈ retainedContinuationBoundary Ω) : A i x = 0 := by
  exact (continuation_boundary_row_average Ω hWide V A i x hx).symm.trans (hA _)

omit [NeZero N] in
/-- The Dirichlet field norm is the same for the two continuations. -/
theorem retained_continuation_field_norm (hG : G.LieInput) (Ω : Set Torus)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (A : Forms) (hA : piF1 hG (D[Ω]) A = A) :
    retainedDirichletFieldNorm Ω V A = retainedDirichletFieldNorm Ω V' A := by
  have hGrad : (fun i : Fin 4 × Fin 4 => (D[Ω]).indicator (Dfw (aC S) V i.1 (A i.2))) =
      fun i : Fin 4 × Fin 4 => (D[Ω]).indicator (Dfw (aC S) V' i.1 (A i.2)) := by
    funext i x
    by_cases hx : x ∈ D[Ω]
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      by_cases hz : x + unit _ i.1 ∈ D[Ω]
      · rw [Dfw, Dfw, hV i.1 x ⟨hx, hz⟩]
      · have hz' : x + unit _ i.1 ∉ bondsOf (D[Ω]) i.2 := fun h => hz h.1
        have h := congrFun (congrFun hA i.2) (x + unit _ i.1)
        change (bondsOf (D[Ω]) i.2).indicator (fun y => piProj hG (A i.2 y)) (x + unit _ i.1) = _ at h
        rw [Set.indicator_of_notMem hz'] at h
        simp [Dfw, ← h, Ad]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  unfold retainedDirichletFieldNorm
  rw [hGrad]

omit [NeZero N] in
private theorem continuation_scalar_zero_off (hG : G.LieInput) (D : Set Fine) (f : Scalars)
    (hf : piF0 hG D f = f) (x : Fine) (hx : x ∉ D) : f x = 0 := by
  have h := congrFun hf x
  change D.indicator (fun y => piProj hG (f y)) x = _ at h
  rwa [Set.indicator_of_notMem hx, eq_comm] at h

omit [NeZero N] in
private theorem continuation_form_zero_off (hG : G.LieInput) (D : Set Fine) (A : Forms)
    (hA : piF1 hG D A = A) (i : Fin 4) (x : Fine) (hx : x ∉ bondsOf D i) : A i x = 0 := by
  have h := congrFun (congrFun hA i) x
  change (bondsOf D i).indicator (fun y => piProj hG (A i y)) x = _ at h
  rwa [Set.indicator_of_notMem hx, eq_comm] at h

omit [NeZero N] in
private theorem continuation_lap_on_domain (hG : G.LieInput) (D : Set Fine) (V V' : Cfg)
    (hV : ∀ i x, x ∈ bondsOf D i → V i x = V' i x)
    (f : Scalars) (hf : piF0 hG D f = f) (x : Fine) (hx : x ∈ D) :
    Lap (aC S) V f x = Lap (aC S) V' f x := by
  unfold Lap
  refine Finset.sum_congr rfl fun i _ => ?_
  let a := aC S
  let y := x - unit _ i
  let z := x + unit _ i
  have hFw : Ad (V i x) (f z) = Ad (V' i x) (f z) := by
    by_cases hz : z ∈ D
    · rw [hV i x ⟨hx, hz⟩]
    · simp [continuation_scalar_zero_off hG D f hf z hz, Ad]
  have hBw : Ad (V i y)⁻¹ (f y) = Ad (V' i y)⁻¹ (f y) := by
    by_cases hy : y ∈ D
    · have hy' : y + unit _ i ∈ D := by dsimp only [y]; rwa [sub_add_cancel]
      rw [hV i y ⟨hy, hy'⟩]
    · simp [continuation_scalar_zero_off hG D f hf y hy, Ad]
  have hDiag (U : Cfg) :
      Dbw a U i (Dfw a U i f) x =
        a⁻¹ • (a⁻¹ • (f x - Ad (U i y)⁻¹ (f y)) -
          a⁻¹ • (Ad (U i x) (f z) - f x)) := by
    simp only [Dbw, Dfw, Config.val, Bool.false_eq_true, ite_false, y, z,
      sub_add_cancel, Ad_smul, Ad_sub, Ad_inv_Ad]
  rw [hDiag V, hDiag V', hFw, hBw]

/-- Both averages and all three scalar operators agree on the
physical domain even when the continuations differ just outside it. -/
theorem retained_continuation_scalar_operators (hG : G.LieInput) (Ω : Set Torus)
    (hWide : WideDom S (D[Ω])) (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (hm : 2 ≤ S.mM)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x) :
    Q[V] = Q[V'] ∧
    Qpseq S (fun _ => True) logM V = Qpseq S (fun _ => True) logM V' ∧
    Gp S hG (fun _ => True) logM V 1 (D[Ω]) = Gp S hG (fun _ => True) logM V' 1 (D[Ω]) ∧
    RsD S hG (fun _ => True) logM V 1 (D[Ω]) = RsD S hG (fun _ => True) logM V' 1 (D[Ω]) ∧
    PsD S hG (fun _ => True) logM V 1 (D[Ω]) = PsD S hG (fun _ => True) logM V' 1 (D[Ω]) := by
  let D := D[Ω]
  let P := piF0 hG D
  let L (U : Cfg) := DeltaP S (fun _ => True) logM U 1
  let Q₀ (U : Cfg) := Qpseq S (fun _ => True) logM U
  let Qs₀ (U : Cfg) := QpseqStar S (fun _ => True) logM U
  have hD (x : Fine) (hx : S.ef x ∈ S.Ω 1) : x ∈ D := hWide x x hx (by rw [dinf_self'']; omega)
  have hI (i : Fin 4) (x : Fine) (hx : x ∈ D) (hx' : x + unit _ i ∈ D) : V i x = V' i x :=
    hV i x ⟨hx, hx'⟩
  have hn := hn_of_mM S hm
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hQ := Qseq_local' hRM' hn hD hWide hI
  have hQp : Q₀ V = Q₀ V' := Qpseq_local' hRM' hn hD hWide hI
  have hQs : Qs₀ V = Qs₀ V' := QpseqStar_local hQp
  have hConstraint := constraintOp0_local hQp (aa := (1 : ℝ))
  have hT : P * L V * P = P * L V' * P := by
    apply LinearMap.ext
    intro f
    let g := P f
    have hg : P g = g := piF0_idem hG D f
    change P (L V g) = P (L V' g)
    funext x
    change D.indicator (fun y => piProj hG (L V g y)) x =
      D.indicator (fun y => piProj hG (L V' g y)) x
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      have h₁ : L V g x = Lap (aC S) V g x + constraintOp0 S (fun _ => True) logM V 1 g x := rfl
      have h₂ : L V' g x = Lap (aC S) V' g x + constraintOp0 S (fun _ => True) logM V' 1 g x := rfl
      rw [h₁, h₂, hConstraint, continuation_lap_on_domain hG D V V' hV g hg x hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hF : Gp S hG (fun _ => True) logM V 1 D = Gp S hG (fun _ => True) logM V' 1 D :=
    cinv_congr' hT
  refine ⟨hQ, hQp, hF, ?_, ?_⟩
  · unfold RsD
    change Rop P (piB S hG D) (Gp S hG (fun _ => True) logM V 1 D) (Q₀ V) (Qs₀ V) =
      Rop P (piB S hG D) (Gp S hG (fun _ => True) logM V' 1 D) (Q₀ V') (Qs₀ V')
    rw [hF, hQp, hQs]
  · unfold PsD
    change Xop (piB S hG D) (Gp S hG (fun _ => True) logM V 1 D) (Q₀ V) (Qs₀ V) =
      Xop (piB S hG D) (Gp S hG (fun _ => True) logM V' 1 D) (Q₀ V') (Qs₀ V')
    rw [hF, hQp, hQs]

omit [NeZero N] in
private theorem continuation_plaq_agree (D : Set Fine) (V V' : Cfg)
    (hV : ∀ i x, x ∈ bondsOf D i → V i x = V' i x) {i j : Fin 4} {x : Fine}
    (hInside : PlaqIn D i j x) :
    ∀ b ∈ supportPlaquetteLinks S i j x, V b.1 b.2 = V' b.1 b.2 :=
  fun b hb => hV b.1 b.2 ((supportPlaquetteLinks_inside S D i j x).mpr hInside hb)

omit [NeZero N] in
private theorem continuation_zero_on_crossing_plaquette (hG : G.LieInput) (Ω : Set Torus)
    (B : Forms) (hB : piF1 hG (D[Ω]) B = B)
    (hZero : ∀ i x, (i, x) ∈ retainedContinuationBoundary Ω → B i x = 0)
    {i j : Fin 4} {x : Fine} (hij : i ≠ j) (hCross : ¬ PlaqIn (D[Ω]) i j x) :
    ∀ b ∈ supportPlaquetteLinks S i j x, B b.1 b.2 = 0 := by
  intro b hb
  by_cases h : b.2 ∈ bondsOf (D[Ω]) b.1
  · exact hZero b.1 b.2 ⟨h, i, j, hij, x, hb, hCross⟩
  · exact continuation_form_zero_off hG (D[Ω]) B hB b.1 b.2 h

omit [NeZero N] in
private theorem continuation_supported_single (hG : G.LieInput) (D : Set Fine)
    (i : Fin 4) (x : Fine) (hx : x ∈ bondsOf D i) (Z : Mat) (hZ : Z ∈ G.lieC) :
    piF1 hG D (single1 i x Z) = single1 i x Z := by
  funext j y
  change (bondsOf D j).indicator
      (fun t => piProj hG ((Pi.single i (Pi.single x Z : Fine → Mat) : Forms) j t)) y =
    (Pi.single i (Pi.single x Z : Fine → Mat) : Forms) j y
  by_cases hEq : j = i ∧ y = x
  · obtain ⟨rfl, rfl⟩ := hEq
    simp only [Set.indicator_of_mem hx, Pi.single_eq_same, RelativeAverage.piProj_self hG hZ]
  · by_cases hy : y ∈ bondsOf D j
    · simp only [Set.indicator_of_mem hy, single_single_apply, ite_eq_right hEq]
      exact RelativeAverage.piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem
    · simp only [Set.indicator_of_notMem hy, single_single_apply, ite_eq_right hEq]

omit [NeZero N] in
/-- A functional which vanishes on all retained Lie directions
outside the boundary bonds has its compressed representative there. -/
private theorem continuation_boundary_support_of_pairing (hG : G.LieInput) (Ω : Set Torus)
    (f : Forms)
    (hf : ∀ B : Forms, piF1 hG (D[Ω]) B = B →
      (∀ i x, (i, x) ∈ retainedContinuationBoundary Ω → B i x = 0) →
      pairForm1 (aC S) B f = 0) :
    RetainedContinuationBoundarySupport Ω (piF1 hG (D[Ω]) f) := by
  intro i x hx
  change (bondsOf (D[Ω]) i).indicator (fun y => piProj hG (f i y)) x = 0
  by_cases hB : x ∈ bondsOf (D[Ω]) i
  · rw [Set.indicator_of_mem hB]
    apply proj_eq hG (GaugeGroup.lieCSubmodule hG).zero_mem
    intro Z hZ
    let B := single1 i x (Matrix.conjTranspose Z)
    have hComp := continuation_supported_single hG (D[Ω]) i x hB (Matrix.conjTranspose Z)
      (GaugeGroup.conjTranspose_mem_lieC hZ)
    have hZero (j : Fin 4) (y : Fine) (hy : (j, y) ∈ retainedContinuationBoundary Ω) : B j y = 0 := by
      change (Pi.single i (Pi.single x (Matrix.conjTranspose Z) : Fine → Mat) : Forms) j y = 0
      rw [single_single_apply, ite_eq_right]
      rintro ⟨rfl, rfl⟩
      exact hx hy
    have h := hf B hComp hZero
    rw [pairForm1_apply, pair1_single1] at h
    rw [sub_zero]
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (aC_ne S))
  · rw [Set.indicator_of_notMem hB]

private theorem continuation_hessian_pairing (hG : G.LieInput) (Ω : Set Torus)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (A B : Forms) (hB : piF1 hG (D[Ω]) B = B)
    (hZero : ∀ i x, (i, x) ∈ retainedContinuationBoundary Ω → B i x = 0) :
    pairForm1 (aC S) B (hessOp (aC S) hG V A) =
      pairForm1 (aC S) B (hessOp (aC S) hG V' A) := by
  have hBL := QLieC.piF1_mem hG (D[Ω]) B
  rw [hB] at hBL
  rw [pairForm1_apply, pairForm1_apply, pair1_hessOp_eq (aC S) hG (aC_ne S) V A hBL,
    pair1_hessOp_eq (aC S) hG (aC_ne S) V' A hBL]
  have hPair (i j : Fin 4) (x : Fine) (hij : i < j) :
      ntr (D1 (aC S) V B i j x * D1 (aC S) V A i j x) =
          ntr (D1 (aC S) V' B i j x * D1 (aC S) V' A i j x) ∧
        hessTermBil (aC S) A B V i j x = hessTermBil (aC S) A B V' i j x := by
    by_cases hin : PlaqIn (D[Ω]) i j x
    · have h := continuation_plaq_agree (D[Ω]) V V' hV hin
      have e₁ := h (i, x) (by simp [supportPlaquetteLinks])
      have e₂ := h (j, x + unit _ i) (by simp [supportPlaquetteLinks])
      have e₃ := h (i, x + unit _ j) (by simp [supportPlaquetteLinks])
      have e₄ := h (j, x) (by simp [supportPlaquetteLinks])
      exact ⟨by simp only [D1, Dfw, e₁, e₄], hessTermBil_congr (aC S) A B e₁ e₂ e₃ e₄⟩
    · have h := continuation_zero_on_crossing_plaquette hG Ω B hB hZero hij.ne hin
      have e₁ := h (i, x) (by simp [supportPlaquetteLinks])
      have e₂ := h (j, x + unit _ i) (by simp [supportPlaquetteLinks])
      have e₃ := h (i, x + unit _ j) (by simp [supportPlaquetteLinks])
      have e₄ := h (j, x) (by simp [supportPlaquetteLinks])
      have hD (U : Cfg) : D1 (aC S) U B i j x = 0 := by
        simp [D1, Dfw, e₁, e₂, e₃, e₄, Ad]
      exact ⟨by rw [hD V, hD V', zero_mul, zero_mul],
        (hessTermBil_zero (aC S) A B V e₁ e₂ e₃ e₄).trans
          (hessTermBil_zero (aC S) A B V' e₁ e₂ e₃ e₄).symm⟩
  apply congrArg₂ (· + ·)
  · unfold pair2
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · unfold pair0
      exact Finset.sum_congr rfl fun x _ => congrArg (fun z => (aC S)^4 * z) (hPair i j x hij).1
    · rfl
  · unfold hessBil
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · exact (hPair i j x hij).2
    · rfl

/-- The projected Hessian difference is supported precisely in the
boundary region under the retained-link agreement. -/
theorem retained_continuation_hessian_boundary (hG : G.LieInput) (Ω : Set Torus)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x) (A : Forms) :
    RetainedContinuationBoundarySupport Ω
      (piF1 hG (D[Ω]) (hessOp (aC S) hG V A - hessOp (aC S) hG V' A)) := by
  apply continuation_boundary_support_of_pairing hG Ω
  intro B hB hZ
  rw [map_sub, continuation_hessian_pairing hG Ω V V' hV A B hB hZ, sub_self]

omit [NeZero N] in
private theorem continuation_supported_divergence (hG : G.LieInput) (D : Set Fine)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf D i → V i x = V' i x)
    (A : Forms) (hA : piF1 hG D A = A) :
    Ds1L (aC S) V A = Ds1L (aC S) V' A := by
  funext x
  change (∑ i, Dbw (aC S) V i (A i) x) = ∑ i, Dbw (aC S) V' i (A i) x
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x - unit _ i ∈ bondsOf D i
  · simp only [Dbw, Config.val, Bool.false_eq_true, ite_false, hV i _ hx]
  · simp [Dbw, continuation_form_zero_off hG D A hA i _ hx, Ad]

omit [NeZero N] in
private theorem continuation_compressed_gradient (hG : G.LieInput) (D : Set Fine)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf D i → V i x = V' i x) (f : Scalars) :
    piF1 hG D (D0L (aC S) V f) = piF1 hG D (D0L (aC S) V' f) := by
  funext i x
  change (bondsOf D i).indicator (fun y => piProj hG (Dfw (aC S) V i f y)) x =
    (bondsOf D i).indicator (fun y => piProj hG (Dfw (aC S) V' i f y)) x
  by_cases hx : x ∈ bondsOf D i
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    simp only [Dfw, hV i x hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- The full Dirichlet precision has the same boundary-supported
difference as its Hessian term on physical fine fields. -/
theorem retained_continuation_precision_boundary (hG : G.LieInput) (Ω : Set Torus)
    (hWide : WideDom S (D[Ω])) (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (hm : 2 ≤ S.mM)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (A : Forms) (hA : piF1 hG (D[Ω]) A = A) :
    RetainedContinuationBoundarySupport Ω
      (piF1 hG (D[Ω]) (DeltaAD S hG (fun _ => True) logM V 1 (D[Ω]) (aC_ne S) A -
        DeltaAD S hG (fun _ => True) logM V' 1 (D[Ω]) (aC_ne S) A)) := by
  let P := piF1 hG (D[Ω])
  let R := RsD S hG (fun _ => True) logM V' 1 (D[Ω])
  let F := R (Ds1L (aC S) V' A)
  obtain ⟨hQ, _, _, hR, _⟩ := retained_continuation_scalar_operators hG Ω hWide hRM hm V V' hV
  have hConstraint := SFBounds.constraintOp_local hQ ((1 : ℝ) : ℂ)
  have hDs := continuation_supported_divergence hG (D[Ω]) V V' hV A hA
  have hD : P (D0L (aC S) V F) = P (D0L (aC S) V' F) :=
    continuation_compressed_gradient hG (D[Ω]) V V' hV F
  have hEq :
      P (DeltaAD S hG (fun _ => True) logM V 1 (D[Ω]) (aC_ne S) A -
        DeltaAD S hG (fun _ => True) logM V' 1 (D[Ω]) (aC_ne S) A) =
      P (hessOp (aC S) hG V A - hessOp (aC S) hG V' A) := by
    simp only [DeltaAD, LinearMap.add_apply, LinearMap.comp_apply, hR, hDs, hConstraint, map_sub, map_add]
    change P (hessOp (aC S) hG V A) + P (D0L (aC S) V F) + _ -
      (P (hessOp (aC S) hG V' A) + P (D0L (aC S) V' F) + _) = _
    rw [hD]
    abel
  rw [hEq]
  exact retained_continuation_hessian_boundary hG Ω V V' hV A

omit [NeZero N] in
private theorem continuation_first_layer_gradient (Ω : Set Torus) (hWide : S.IsWide Ω)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (f : Scalars) (hf : ∀ x ∉ S.toDomSeq.Ω 1, f x = 0) :
    D0L (aC S) V f = D0L (aC S) V' f := by
  funext i x
  change Dfw (aC S) V i f x = Dfw (aC S) V' i f x
  by_cases hx : x ∈ bondsOf (D[Ω]) i
  · simp only [Dfw, hV i x hx]
  · have hOut := continuation_exterior_off_active Ω hWide i x hx
    have hz : x + unit _ i ∉ S.toDomSeq.Ω 1 := fun h => hOut (Or.inr h)
    simp [Dfw, hf _ hz, Ad]

/-- The scalar gauge potential agrees on supported input and
vanishes away from the first layer; its physical gauge subtraction
therefore agrees as an ambient form. -/
theorem retained_continuation_gauge_function (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (hm : 2 ≤ S.mM)
    (V V' : Cfg) (J J' : Forms) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (hPair : RetainedNestedDirichletPairData hG Ω V J)
    (A : Forms) (hA : piF1 hG (D[Ω]) A = A) :
    let d := retainedFunctionalData Ω V J
    let d' := retainedFunctionalData Ω V' J'
    let lam := dirichletGaugeFunction S hG d A
    lam = dirichletGaugeFunction S hG d' A ∧
    (∀ x : Fine, x ∉ S.toDomSeq.Ω 1 → lam x = 0) ∧
    dirichletPcal hG d A = dirichletPcal hG d' A := by
  intro d d' lam
  have hFine := (retained_landau_wide_domain_conditions Ω hWide).1
  obtain ⟨_, _, hF, hR, _⟩ := retained_continuation_scalar_operators hG Ω hFine hRM hm V V' hV
  have hSrc := continuation_supported_divergence hG (D[Ω]) V V' hV A hA
  have hEq : lam = dirichletGaugeFunction S hG d' A := by
    change Gp S hG (fun _ => True) logM V 1 (D[Ω])
      (RsD S hG (fun _ => True) logM V 1 (D[Ω]) (Ds1L (aC S) V A)) =
      Gp S hG (fun _ => True) logM V' 1 (D[Ω])
        (RsD S hG (fun _ => True) logM V' 1 (D[Ω]) (Ds1L (aC S) V' A))
    rw [hF, hR, hSrc]
  have hSupp : piF0 hG (D[Ω]) lam = lam := dirichletGaugeFunction_supported hG d A
  have hQ : Qpseq S (fun _ => True) logM V lam = 0 := by
    have h := dirichletGaugeFunction_average S hG d hPair.base.2.1 A
    change piB S hG (D[Ω]) (Qpseq S (fun _ => True) logM V lam) = 0 at h
    rwa [hPair.scalarAverage _ hSupp] at h
  have hZero (x : Fine) (hx : x ∉ S.toDomSeq.Ω 1) : lam x = 0 :=
    scalar_avg_kernel_support S (fun _ => True) logM V lam hQ x
      (fun hz => hx (S.mem_toDomSeq_Ω.mpr hz))
  refine ⟨hEq, hZero, ?_⟩
  change A - D0L (aC S) V lam = A - D0L (aC S) V' (dirichletGaugeFunction S hG d' A)
  rw [← hEq]
  rw [continuation_first_layer_gradient Ω hWide V V' hV lam hZero]

omit [NeZero N] in
private theorem continuation_defect_zero_at (U : Cfg) (l m : Scalars) (A : Forms) (i : Fin 4) (x : Fine)
    (h₀ : l x = 0) (h₁ : l (x + unit _ i) = 0) :
    (defect1 U l A + defect3 (aC S) U l m) i x = 0 := by
  change (Complex.I • brk (l x) (A i x) -
    Complex.I • brk (A i x) (Ad (U i x) (l (x + unit _ i)))) -
    Complex.I • brk (l x) (D0 (aC S) U m i x) = 0
  rw [h₀, h₁]
  simp [brk, Ad]

omit [NeZero N] in
private theorem continuation_gauge_defect_pairing (Ω : Set Torus) (hWide : S.IsWide Ω)
    (V V' : Cfg) (J J' A : Forms) (l m : Scalars)
    (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (hJ : ∀ i x, x ∈ bondsOf (D[Ω]) i → (i, x) ∉ retainedContinuationBoundary Ω → J i x = J' i x)
    (hl : ∀ x : Fine, x ∉ S.toDomSeq.Ω 1 → l x = 0) :
    pairForm1 (aC S) (defect1 V l A + defect3 (aC S) V l m) J =
      pairForm1 (aC S) (defect1 V' l A + defect3 (aC S) V' l m) J' := by
  rw [pairForm1_apply, pairForm1_apply]
  unfold pair1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pair0
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hb : x ∈ bondsOf (D[Ω]) i ∧ (i, x) ∉ retainedContinuationBoundary Ω
  · have hV₀ := hV i x hb.1
    have hD : D0 (aC S) V m i x = D0 (aC S) V' m i x := by
      change Dfw (aC S) V i m x = Dfw (aC S) V' i m x
      unfold Dfw
      rw [hV₀]
    have hEq : (defect1 V l A + defect3 (aC S) V l m) i x =
        (defect1 V' l A + defect3 (aC S) V' l m) i x := by
      change (Complex.I • brk (l x) (A i x) -
        Complex.I • brk (A i x) (Ad (V i x) (l (x + unit _ i)))) -
        Complex.I • brk (l x) (D0 (aC S) V m i x) =
        (Complex.I • brk (l x) (A i x) -
        Complex.I • brk (A i x) (Ad (V' i x) (l (x + unit _ i)))) -
        Complex.I • brk (l x) (D0 (aC S) V' m i x)
      rw [hD, hV₀]
    rw [hEq, hJ i x hb.1 hb.2]
  · have hOff := continuation_bad_bond_off_active Ω hWide i x hb
    have h₀ := hl x (fun h => hOff (Or.inl h))
    have h₁ := hl (x + unit _ i) (fun h => hOff (Or.inr h))
    have hG (U : Cfg) := continuation_defect_zero_at U l m A i x h₀ h₁
    simp only [hG V, hG V', zero_mul]

private theorem continuation_first_correction_pairing (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (hm : 2 ≤ S.mM)
    (V V' : Cfg) (J J' : Forms) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (hJ : ∀ i x, x ∈ bondsOf (D[Ω]) i → (i, x) ∉ retainedContinuationBoundary Ω → J i x = J' i x)
    (hData : RetainedNestedDirichletPairData hG Ω V J)
    (A B : Forms) (hA : piF1 hG (D[Ω]) A = A) (hB : piF1 hG (D[Ω]) B = B) :
    pairForm1 (aC S) (dirichletDeltaPi S hG (retainedFunctionalData Ω V J) A) B =
      pairForm1 (aC S) (dirichletDeltaPi S hG (retainedFunctionalData Ω V' J') A) B := by
  let d := retainedFunctionalData Ω V J
  let d' := retainedFunctionalData Ω V' J'
  let la := dirichletGaugeFunction S hG d A
  let lb := dirichletGaugeFunction S hG d B
  obtain ⟨heA, hZa, _⟩ := retained_continuation_gauge_function hG Ω hWide hRM hm V V' J J' hV hData A hA
  obtain ⟨heB, hZb, _⟩ := retained_continuation_gauge_function hG Ω hWide hRM hm V V' J J' hV hData B hB
  change la = dirichletGaugeFunction S hG d' A at heA
  change lb = dirichletGaugeFunction S hG d' B at heB
  have e₁ := continuation_gauge_defect_pairing Ω hWide V V' J J' B la lb hV hJ hZa
  have e₂ := continuation_gauge_defect_pairing Ω hWide V V' J J' A lb la hV hJ hZb
  unfold dirichletDeltaPi deltaPiFor
  rw [symOp_spec, symOp_spec]
  change (2 : ℂ)⁻¹ * (pairForm1 (aC S) (defect1 V la B + defect3 (aC S) V la lb) J +
      pairForm1 (aC S) (defect1 V lb A + defect3 (aC S) V lb la) J) =
    (2 : ℂ)⁻¹ * (pairForm1 (aC S)
      (defect1 V' (dirichletGaugeFunction S hG d' A) B +
        defect3 (aC S) V' (dirichletGaugeFunction S hG d' A) (dirichletGaugeFunction S hG d' B)) J' +
      pairForm1 (aC S) (defect1 V' (dirichletGaugeFunction S hG d' B) A +
        defect3 (aC S) V' (dirichletGaugeFunction S hG d' B) (dirichletGaugeFunction S hG d' A)) J')
  rw [← heA, ← heB, e₁, e₂]

private theorem continuation_compressed_operator_from_pairing (hG : G.LieInput) (Ω : Set Torus)
    (u v : Forms) (h : ∀ B : Forms, piF1 hG (D[Ω]) B = B →
      pairForm1 (aC S) u B = pairForm1 (aC S) v B) :
    piF1 hG (D[Ω]) u = piF1 hG (D[Ω]) v := by
  let P := piF1 hG (D[Ω])
  change P u = P v
  apply sub_eq_zero.mp
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro B
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero,
    CriticalSequence.piF1_symm hG (D[Ω]) (aC S) u B,
    CriticalSequence.piF1_symm hG (D[Ω]) (aC S) v B]
  exact h (P B) (piF1_idem hG (D[Ω]) B)

/-- The compressed first correction ignores the continuation of both
entries of the pair. -/
theorem retained_continuation_first_correction (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (hm : 2 ≤ S.mM)
    (V V' : Cfg) (J J' : Forms) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (hJ : ∀ i x, x ∈ bondsOf (D[Ω]) i → (i, x) ∉ retainedContinuationBoundary Ω → J i x = J' i x)
    (hData : RetainedNestedDirichletPairData hG Ω V J)
    (A : Forms) (hA : piF1 hG (D[Ω]) A = A) :
    piF1 hG (D[Ω]) (dirichletDeltaPi S hG (retainedFunctionalData Ω V J) A) =
      piF1 hG (D[Ω]) (dirichletDeltaPi S hG (retainedFunctionalData Ω V' J') A) :=
  continuation_compressed_operator_from_pairing hG Ω _ _ fun B hB =>
    continuation_first_correction_pairing hG Ω hWide hRM hm V V' J J' hV hJ hData A B hA hB

set_option maxRecDepth 4096 in
/-- Boundary terms in the precision or source change only the
layer multiplier of a constrained response. -/
private theorem continuation_constrained_response_eq (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (V V' : Cfg) (hQ : Q[V] = Q[V'])
    (T T' : Module.End ℂ Forms) (μ : LBond S → Mat) (f f' : Forms) :
    let P := piF1 hG (D[Ω])
    let F := cinv P T
    let F' := cinv P T'
    let _Qs := QseqStar S (fun _ => True) logM V
    IsUnit (ckern P T) → IsUnit (ckern P T') →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG (ΩD := Ω) V F)) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG (ΩD := Ω) V' F')) →
    (∀ u : Forms, P u = u → ∀ c : retainedLayerBonds S Ω, Q[V] u c.val ∈ G.lieC) →
    (∀ u : Forms, P u = u → ∀ c : retainedLayerBonds S Ω, Q[V'] u c.val ∈ G.lieC) →
    (∀ u : Forms, P u = u → RetainedContinuationBoundarySupport Ω (P (T u - T' u))) →
    RetainedContinuationBoundarySupport Ω (P (f - f')) →
    retainedNestedConstrainedResponse hG Ω V T μ f =
      retainedNestedConstrainedResponse hG Ω V' T' μ f' := by
  intro P F F' Qs hT hT' hY hY' hLie hLie' hPrecision hSource
  let A := retainedNestedConstrainedResponse hG Ω V T μ f
  let A' := retainedNestedConstrainedResponse hG Ω V' T' μ f'
  obtain ⟨hA, hAvg, hEq⟩ := retained_nested_response_equations hG Ω V T μ f hT hY hLie
  obtain ⟨hA', hAvg', ν', hν', hEq'⟩ := retained_nested_response_equations hG Ω V' T' μ f' hT' hY' hLie'
  have hAvgEq (c : retainedLayerBonds S Ω) : Q[V] A' c.val = Q[V] A c.val := by
    rw [hQ] at hAvg ⊢
    exact (hAvg' c).trans (hAvg c).symm
  let g := P (T A' - T' A') - P (f - f')
  have hg : P g = g := by
    dsimp only [g]
    rw [map_sub, piF1_idem, piF1_idem]
  have hBound : RetainedContinuationBoundarySupport Ω g := by
    intro i x hx
    change P (T A' - T' A') i x - P (f - f') i x = 0
    rw [hPrecision A' hA' i x hx, hSource i x hx, sub_self]
  obtain ⟨η, hη, hBoundary⟩ := retained_continuation_boundary_adjoint hG Ω hWide V g hg hBound
  let ν := ν' + η
  have hν (c : retainedLayerBonds S Ω) : ν c ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).add_mem (hν' c) (hη c)
  have hExt : extendLayerData S ν = extendLayerData S ν' + extendLayerData S η := by
    simp only [ν, ← retainedLayerExtendL_eq, map_add]
  have hQs := QseqStar_local hQ
  have he' : P (T' A') = P f' + P (Qs (extendLayerData S ν')) := by
    change P (T' A') = P f' + P (QseqStar S (fun _ => True) logM V (extendLayerData S ν'))
    rw [hQs]
    exact hEq'
  have he : P (T A') = P f + P (Qs (extendLayerData S ν)) := by
    have hb := congrArg P hBoundary
    change P (Qs (extendLayerData S η)) = P g at hb
    rw [hg] at hb
    rw [hExt, map_add, map_add, hb]
    dsimp only [g]
    rw [map_sub, map_sub, he']
    abel
  exact (retained_nested_constrained_unique hG Ω V T f A' A hT hY hLie hA' hA hAvgEq
    ⟨ν, hν, he⟩ hEq).symm

private theorem continuation_response_zero_boundary (hG : G.LieInput) (Ω : Set Torus) (hWide : S.IsWide Ω)
    (V : Cfg) (T : Module.End ℂ Forms) (μ : LBond S → Mat) (f : Forms)
    (hμ : ∀ c : LBond S, c.scale = 0 → μ c = 0) :
    let P := piF1 hG (D[Ω])
    let F := cinv P T
    IsUnit (ckern P T) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG (ΩD := Ω) V F)) →
    (∀ u : Forms, P u = u → ∀ c : retainedLayerBonds S Ω, Q[V] u c.val ∈ G.lieC) →
    ∀ i x, (i, x) ∈ retainedContinuationBoundary Ω →
      retainedNestedConstrainedResponse hG Ω V T μ f i x = 0 := by
  intro P F hT hY hLie i x hx
  let c := retainedContinuationBoundaryRow Ω hWide i x hx
  have hc : c.val.scale = 0 := rfl
  have h := (retained_nested_response_equations hG Ω V T μ f hT hY hLie).2.1 c
  change Q[V] (retainedNestedConstrainedResponse hG Ω V T μ f) c.val = piProj hG (μ c.val) at h
  rw [hμ _ hc, RelativeAverage.piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem] at h
  exact (continuation_boundary_row_average Ω hWide V _ i x hx).symm.trans h

omit [NeZero N] in
private theorem continuation_projected_current_boundary (hG : G.LieInput) (Ω : Set Torus)
    (J J' : Forms)
    (hJ : ∀ i x, x ∈ bondsOf (D[Ω]) i → (i, x) ∉ retainedContinuationBoundary Ω → J i x = J' i x) :
    RetainedContinuationBoundarySupport Ω (piF1 hG (D[Ω]) (J - J')) := by
  intro i x hx
  change (bondsOf (D[Ω]) i).indicator (fun y => piProj hG (J i y - J' i y)) x = 0
  by_cases h : x ∈ bondsOf (D[Ω]) i
  · rw [Set.indicator_of_mem h, hJ i x h hx, sub_self]
    exact RelativeAverage.piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem
  · rw [Set.indicator_of_notMem h]

omit [NeZero N] in
private theorem continuation_current_pairing (hG : G.LieInput) (Ω : Set Torus) (J J' A : Forms)
    (hJ : ∀ i x, x ∈ bondsOf (D[Ω]) i → (i, x) ∉ retainedContinuationBoundary Ω → J i x = J' i x)
    (hA : piF1 hG (D[Ω]) A = A)
    (hZero : ∀ i x, (i, x) ∈ retainedContinuationBoundary Ω → A i x = 0) :
    pairForm1 (aC S) J A = pairForm1 (aC S) J' A := by
  rw [pairForm1_apply, pairForm1_apply]
  unfold pair1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pair0
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ bondsOf (D[Ω]) i ∧ (i, x) ∉ retainedContinuationBoundary Ω
  · rw [hJ i x h.1 h.2]
  · have hz : A i x = 0 := by
      by_cases hE : (i, x) ∈ retainedContinuationBoundary Ω
      · exact hZero i x hE
      · exact continuation_form_zero_off hG (D[Ω]) A hA i x (fun hD => h ⟨hD, hE⟩)
    rw [hz, mul_zero, mul_zero]

omit [NeZero N] in
private theorem continuation_precision_subtract (hG : G.LieInput) (Ω : Set Torus)
    (T T' C C' : Module.End ℂ Forms) (A : Forms)
    (hC : piF1 hG (D[Ω]) (C A) = piF1 hG (D[Ω]) (C' A)) :
    piF1 hG (D[Ω]) ((T - C) A - (T' - C') A) = piF1 hG (D[Ω]) (T A - T' A) := by
  simp only [LinearMap.sub_apply, map_sub, hC]
  abel

private theorem continuation_first_lifts (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (hm : 2 ≤ S.mM)
    (V V' : Cfg) (J J' : Forms) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (hJ : ∀ i x, x ∈ bondsOf (D[Ω]) i → (i, x) ∉ retainedContinuationBoundary Ω → J i x = J' i x)
    (hData : RetainedNestedDirichletPairData hG Ω V J) (hData' : RetainedNestedDirichletPairData hG Ω V' J')
    (hQ : Q[V] = Q[V']) :
    dirichletHpi hG Ω V J = dirichletHpi hG Ω V' J' ∧ dirichletH0 hG Ω V = dirichletH0 hG Ω V' := by
  let P := piF1 hG (D[Ω])
  let T (U : Cfg) := DeltaAD S hG (fun _ => True) logM U 1 (D[Ω]) (aC_ne S)
  let C (U : Cfg) (I : Forms) := dirichletDeltaPi S hG (retainedFunctionalData Ω U I)
  have hFine := (retained_landau_wide_domain_conditions Ω hWide).1
  have hBase (A : Forms) (hA : P A = A) : RetainedContinuationBoundarySupport Ω (P (T V A - T V' A)) :=
    retained_continuation_precision_boundary hG Ω hFine hRM hm V V' hV A hA
  have hFirst (A : Forms) (hA : P A = A) :
      RetainedContinuationBoundarySupport Ω (P ((T V - C V J) A - (T V' - C V' J') A)) := by
    rw [continuation_precision_subtract hG Ω _ _ _ _ A
      (retained_continuation_first_correction hG Ω hWide hRM hm V V' J J' hV hJ hData A hA)]
    exact hBase A hA
  have hSrc : RetainedContinuationBoundarySupport Ω (P ((0 : Forms) - 0)) := by
    rw [sub_self, map_zero]
    exact fun _ _ _ => rfl
  constructor
  · apply LinearMap.ext
    intro μ
    have h := continuation_constrained_response_eq hG Ω hWide V V' hQ (T V - C V J) (T V' - C V' J')
      μ 0 0 hData.first hData'.first hData.firstLayer hData'.firstLayer
      hData.vectorAverage hData'.vectorAverage hFirst hSrc
    simpa only [retainedNestedConstrainedResponse, map_zero, sub_zero, zero_add, dirichletHpi,
      dirichletGpi, LinearMap.comp_apply, T, C] using h
  · apply LinearMap.ext
    intro μ
    have h := continuation_constrained_response_eq hG Ω hWide V V' hQ (T V) (T V')
      μ 0 0 hData.base.2.2 hData'.base.2.2 hData.baseLayer hData'.baseLayer
      hData.vectorAverage hData'.vectorAverage hBase hSrc
    simpa only [retainedNestedConstrainedResponse, map_zero, sub_zero, zero_add, dirichletH0,
      GsD, LinearMap.comp_apply, T] using h

private theorem continuation_Hpi_zero_boundary (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (V : Cfg) (J : Forms) (hData : RetainedNestedDirichletPairData hG Ω V J)
    (μ : LBond S → Mat) (hμ : ∀ c : LBond S, c.scale = 0 → μ c = 0) :
    ∀ i x, (i, x) ∈ retainedContinuationBoundary Ω → dirichletHpi hG Ω V J μ i x = 0 := by
  have h := continuation_response_zero_boundary hG Ω hWide V
    (DeltaAD S hG (fun _ => True) logM V 1 (D[Ω]) (aC_ne S) -
      dirichletDeltaPi S hG (retainedFunctionalData Ω V J)) μ 0 hμ
    hData.first hData.firstLayer hData.vectorAverage
  simpa only [retainedNestedConstrainedResponse, map_zero, sub_zero, zero_add, dirichletHpi,
    dirichletGpi, LinearMap.comp_apply] using h

private theorem continuation_second_correction (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (V V' : Cfg) (J J' : Forms)
    (hData : RetainedNestedDirichletPairData hG Ω V J)
    (hJ : ∀ i x, x ∈ bondsOf (D[Ω]) i → (i, x) ∉ retainedContinuationBoundary Ω → J i x = J' i x)
    (hH : dirichletHpi hG Ω V J = dirichletHpi hG Ω V' J')
    (hC₂ : C2 S (fun _ => True) logM V = C2 S (fun _ => True) logM V') :
    dirichletDelta2 hG Ω V J = dirichletDelta2 hG Ω V' J' := by
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let C := C2 S (fun _ => True) logM V
  let L := C.compr₂ ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG Ω V J))
  let L' := C.compr₂ ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG Ω V' J'))
  have hEq : L = L' := by
    apply LinearMap.ext
    intro A
    apply LinearMap.ext
    intro A'
    let μ := C A A'
    let u := dirichletHpi hG Ω V J μ
    have hu : piF1 hG (D[Ω]) u = u := P_cinv (piF1_idem hG (D[Ω])) _
    have hZero := continuation_Hpi_zero_boundary hG Ω hWide V J hData μ
      (fun c hc => retained_nested_quadratic_zero_scale V A A' c hc)
    have e := continuation_current_pairing hG Ω J J' u hJ hu hZero
    have ht : pairLB S N (dirichletHpiTransposeCurrent hG Ω V J) μ = B J u :=
      transpose_spec _ _ _ _ _ _
    have ht' : pairLB S N (dirichletHpiTransposeCurrent hG Ω V' J') μ =
        B J' (dirichletHpi hG Ω V' J' μ) := transpose_spec _ _ _ _ _ _
    change (2 : ℂ) * pairLB S N (dirichletHpiTransposeCurrent hG Ω V J) μ =
      (2 : ℂ) * pairLB S N (dirichletHpiTransposeCurrent hG Ω V' J') μ
    rw [ht, ht', ← hH]
    exact congrArg (fun z : ℂ => 2 * z) e
  unfold dirichletDelta2
  rw [← hC₂]
  exact congrArg (symOp B (pairForm1_nondegenerate (a0_pos S))) hEq

private theorem continuation_projected_quadratic (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (hm : 2 ≤ S.mM)
    (V V' : Cfg) (J J' : Forms) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (hData : RetainedNestedDirichletPairData hG Ω V J) (hData' : RetainedNestedDirichletPairData hG Ω V' J')
    (hC : dirichletDelta2 hG Ω V J = dirichletDelta2 hG Ω V' J')
    (A : Forms) (hA : piF1 hG (D[Ω]) A = A) :
    piF1 hG (D[Ω]) (dirichletDelta2pi hG Ω V J A) =
      piF1 hG (D[Ω]) (dirichletDelta2pi hG Ω V' J' A) := by
  apply continuation_compressed_operator_from_pairing hG Ω
  intro B hB
  let d := retainedFunctionalData Ω V J
  let d' := retainedFunctionalData Ω V' J'
  have hpA := (retained_continuation_gauge_function hG Ω hWide hRM hm V V' J J' hV hData A hA).2.2
  have hpB := (retained_continuation_gauge_function hG Ω hWide hRM hm V V' J J' hV hData B hB).2.2
  change pairForm1 (aC S) (dirichletPcalT hG d (dirichletDelta2 hG Ω V J (dirichletPcal hG d A))) B =
    pairForm1 (aC S) (dirichletPcalT hG d' (dirichletDelta2 hG Ω V' J' (dirichletPcal hG d' A))) B
  rw [dirichletPcalT_transpose hG d hData.base.1 hData.base.2.1,
    dirichletPcalT_transpose hG d' hData'.base.1 hData'.base.2.1, hC, hpA, hpB]

private theorem continuation_green_outputs (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (hm : 2 ≤ S.mM)
    (V V' : Cfg) (J J' : Forms) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (hJ : ∀ i x, x ∈ bondsOf (D[Ω]) i → (i, x) ∉ retainedContinuationBoundary Ω → J i x = J' i x)
    (hData : RetainedContinuationPairData hG Ω V J) (hData' : RetainedContinuationPairData hG Ω V' J')
    (hQ : Q[V] = Q[V']) (hC : dirichletDelta2 hG Ω V J = dirichletDelta2 hG Ω V' J') :
    dirichletH1 hG Ω V J = dirichletH1 hG Ω V' J' ∧
    retainedSecondProjectedGreen hG Ω V J = retainedSecondProjectedGreen hG Ω V' J' ∧
    retainedContinuationFirstGreen hG Ω V J = retainedContinuationFirstGreen hG Ω V' J' ∧
    retainedSecondProjectedGreen hG Ω V J J = retainedSecondProjectedGreen hG Ω V' J' J' := by
  let P := piF1 hG (D[Ω])
  let T (U : Cfg) := DeltaAD S hG (fun _ => True) logM U 1 (D[Ω]) (aC_ne S)
  let Cπ (U : Cfg) (I : Forms) := dirichletDeltaPi S hG (retainedFunctionalData Ω U I)
  have hFine := (retained_landau_wide_domain_conditions Ω hWide).1
  have hBase (A : Forms) (hA : P A = A) : RetainedContinuationBoundarySupport Ω (P (T V A - T V' A)) :=
    retained_continuation_precision_boundary hG Ω hFine hRM hm V V' hV A hA
  have hFirst (A : Forms) (hA : P A = A) : RetainedContinuationBoundarySupport Ω
      (P (dirichletG1Operator hG Ω V J A - dirichletG1Operator hG Ω V' J' A)) := by
    change RetainedContinuationBoundarySupport Ω
      (P ((T V - (Cπ V J + dirichletDelta2pi hG Ω V J)) A -
        (T V' - (Cπ V' J' + dirichletDelta2pi hG Ω V' J')) A))
    have hSum : P ((Cπ V J + dirichletDelta2pi hG Ω V J) A) =
        P ((Cπ V' J' + dirichletDelta2pi hG Ω V' J') A) := by
      simp only [LinearMap.add_apply, map_add]
      exact congrArg₂ (· + ·)
        (retained_continuation_first_correction hG Ω hWide hRM hm V V' J J' hV hJ hData.1 A hA)
        (continuation_projected_quadratic hG Ω hWide hRM hm V V' J J' hV hData.1 hData'.1 hC A hA)
    rw [continuation_precision_subtract hG Ω _ _ _ _ A hSum]
    exact hBase A hA
  have hSecond (A : Forms) (hA : P A = A) : RetainedContinuationBoundarySupport Ω
      (P (dirichletGcOperator hG Ω V J A - dirichletGcOperator hG Ω V' J' A)) := by
    change RetainedContinuationBoundarySupport Ω
      (P ((T V - dirichletDelta2 hG Ω V J) A - (T V' - dirichletDelta2 hG Ω V' J') A))
    rw [continuation_precision_subtract hG Ω _ _ _ _ A
      (congrArg (fun L : Module.End ℂ Forms => P (L A)) hC)]
    exact hBase A hA
  have hSource (f : Forms) : RetainedContinuationBoundarySupport Ω (P (f - f)) := by
    rw [sub_self, map_zero]
    exact fun _ _ _ => rfl
  have hR₁ (μ : LBond S → Mat) (f : Forms) :=
    continuation_constrained_response_eq hG Ω hWide V V' hQ
      (dirichletG1Operator hG Ω V J) (dirichletG1Operator hG Ω V' J') μ f f
      hData.2.1 hData'.2.1 hData.2.2 hData'.2.2 hData.1.vectorAverage hData'.1.vectorAverage hFirst (hSource f)
  have hR₂ (f f' : Forms) (hf : RetainedContinuationBoundarySupport Ω (P (f - f'))) :=
    continuation_constrained_response_eq hG Ω hWide V V' hQ
      (dirichletGcOperator hG Ω V J) (dirichletGcOperator hG Ω V' J') 0 f f'
      hData.1.second hData'.1.second hData.1.secondLayer hData'.1.secondLayer
        hData.1.vectorAverage hData'.1.vectorAverage hSecond hf
  have hGc (f f' : Forms) (hf : RetainedContinuationBoundarySupport Ω (P (f - f'))) :
      retainedSecondProjectedGreen hG Ω V J f = retainedSecondProjectedGreen hG Ω V' J' f' := by
    simpa only [retainedNestedConstrainedResponse, retainedSecondProjectedGreen, dirichletGc,
      map_neg, sub_eq_add_neg, zero_add,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply] using hR₂ f f' hf
  refine ⟨?_, LinearMap.ext fun f => hGc f f (hSource f), ?_,
    hGc J J' (continuation_projected_current_boundary hG Ω J J' hJ)⟩
  · apply LinearMap.ext
    intro μ
    simpa only [retainedNestedConstrainedResponse, map_zero, sub_zero, zero_add, dirichletH1,
      dirichletG1, LinearMap.comp_apply] using hR₁ μ 0
  · apply LinearMap.ext
    intro f
    simpa only [retainedNestedConstrainedResponse, retainedContinuationFirstGreen, dirichletH1, dirichletG1,
      map_neg, sub_eq_add_neg, zero_add, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.comp_apply] using hR₁ 0 f

/-- Clause (i) of continuation independence for the actual physical pair. -/
theorem retained_continuation_operators (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (hm : 2 ≤ S.mM) (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (V V' : Cfg) (J J' : Forms) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (hJ : ∀ i x, x ∈ bondsOf (D[Ω]) i → (i, x) ∉ retainedContinuationBoundary Ω → J i x = J' i x)
    (hData : RetainedContinuationPairData hG Ω V J) (hData' : RetainedContinuationPairData hG Ω V' J') :
    RetainedContinuationOperatorsAt hG Ω V V' J J' := by
  have hFine := (retained_landau_wide_domain_conditions Ω hWide).1
  obtain ⟨hQ, _, hF, hR, hP⟩ := retained_continuation_scalar_operators hG Ω hFine hRM hm V V' hV
  obtain ⟨hH, hH₀⟩ := continuation_first_lifts hG Ω hWide hRM hm V V' J J' hV hJ hData.1 hData'.1 hQ
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hC₂ := retained_pair_quadratic_average_locality_of_bonds (D[Ω]) V V' hFine hRM' (hn_of_mM S hm)
    (fun i x hx hx' => hV i x ⟨hx, hx'⟩)
  have hΔ := continuation_second_correction hG Ω hWide V V' J J' hData.1 hJ hH hC₂
  obtain ⟨hH₁, hG₂, hG₁, hSource⟩ :=
    continuation_green_outputs hG Ω hWide hRM hm V V' J J' hV hJ hData hData' hQ hΔ
  exact ⟨hQ, hF, hR, hP, hH, hH₀, hH₁, hG₂, hG₁, hΔ, hSource⟩

/-- The nonlinear remainder at each retained row reads only the
bonds of the domain. -/
theorem retained_continuation_remainder (Ω : Set Torus) (hWide : S.IsWide Ω)
    (hm : 2 ≤ S.mM) (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x) (hQ : Q[V] = Q[V']) :
    retainedConstraintRemainder Ω V = retainedConstraintRemainder Ω V' := by
  have hFine := (retained_landau_wide_domain_conditions Ω hWide).1
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  funext A c
  have hR := retained_pair_relative_average_locality (D[Ω]) V V' hFine hRM' (hn_of_mM S hm)
    (fun i x hx hx' => hV i x ⟨hx, hx'⟩) c.val
  simp only [retainedConstraintRemainder, RemainderLink.Cseq, hR, RemainderLink.Lseq_apply, hQ]

private theorem continuation_linearising_equality (hG : G.LieInput) (Ω : Set Torus)
    (V V' : Cfg) (J J' : Forms) {B θ c₄ κ κ' : ℝ}
    (C C' : Forms → Rows[Ω])
    (hH : dirichletHpi hG Ω V J = dirichletHpi hG Ω V' J')
    (hR : retainedConstraintRemainder Ω V = retainedConstraintRemainder Ω V')
    (hC : RetainedLinearisingPairAt Ω V (retainedLinearisingHpi hG Ω V J) B θ c₄ κ κ' C)
    (hC' : RetainedLinearisingPairAt Ω V' (retainedLinearisingHpi hG Ω V' J') B θ c₄ κ κ' C') :
    ∀ A : Forms, landauValueNorm (fun _ => 1) (-1) A ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
      C A = C' A ∧ continuationTransform hG Ω V J C A = continuationTransform hG Ω V' J' C' A := by
  intro A hA
  have hH' : retainedLinearisingHpi hG Ω V J = retainedLinearisingHpi hG Ω V' J' := by
    unfold retainedLinearisingHpi
    rw [hH]
  obtain ⟨w, _, hUnique⟩ := hC.fixed A hA
  obtain ⟨hSize, hEq⟩ := hC'.solves A hA
  have he : C' A = retainedConstraintRemainder Ω V (A - retainedLinearisingHpi hG Ω V J (C' A)) := by
    rw [hR, hH']
    exact hEq
  have h : C A = C' A := (hUnique (C A) (hC.solves A hA)).trans (hUnique (C' A) ⟨hSize, he⟩).symm
  exact ⟨h, by unfold continuationTransform; rw [h, hH']⟩

/-- The form which keeps just the possible boundary dependence. -/
private def continuationBoundaryCutL (Ω : Set Torus) : Module.End ℂ Forms where
  toFun A i := ({x : Fine | (i, x) ∈ retainedContinuationBoundary Ω}).indicator (A i)
  map_add' A B := by
    funext i x
    by_cases hx : (i, x) ∈ retainedContinuationBoundary Ω <;> simp [hx]
  map_smul' k A := by
    funext i x
    by_cases hx : (i, x) ∈ retainedContinuationBoundary Ω <;> simp [hx]

omit [NeZero N] in
private theorem continuation_boundary_cut_apply (Ω : Set Torus) (A : Forms) (i : Fin 4) (x : Fine) :
    continuationBoundaryCutL Ω A i x = if (i, x) ∈ retainedContinuationBoundary Ω then A i x else 0 := by
  rfl

omit [NeZero N] in
private theorem continuation_boundary_cut_supported (hG : G.LieInput) (Ω : Set Torus)
    (A : Forms) (hA : piF1 hG (D[Ω]) A = A) :
    piF1 hG (D[Ω]) (continuationBoundaryCutL Ω A) = continuationBoundaryCutL Ω A := by
  funext i x
  change (bondsOf (D[Ω]) i).indicator (fun y => piProj hG (continuationBoundaryCutL Ω A i y)) x = _
  by_cases hx : x ∈ bondsOf (D[Ω]) i
  · have hA₀ := congrFun (congrFun hA i) x
    change (bondsOf (D[Ω]) i).indicator (fun y => piProj hG (A i y)) x = A i x at hA₀
    rw [Set.indicator_of_mem hx] at hA₀
    rw [Set.indicator_of_mem hx, continuation_boundary_cut_apply]
    split_ifs
    · exact hA₀
    · exact RelativeAverage.piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem
  · rw [Set.indicator_of_notMem hx, continuation_boundary_cut_apply, ite_eq_right]
    exact fun h => hx h.1

private theorem continuation_action_difference (hG : G.LieInput) (Ω : Set Torus)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (A B : Forms) (hA : piF1 hG (D[Ω]) A = A) (hB : piF1 hG (D[Ω]) B = B)
    (hE : ∀ i x, (i, x) ∈ retainedContinuationBoundary Ω → A i x = B i x) :
    action (expMul (aC S) A V) - action V - (action (expMul (aC S) A V') - action V') =
      action (expMul (aC S) B V) - action V - (action (expMul (aC S) B V') - action V') := by
  have ht (i j : Fin 4) (x : Fine) (hij : i < j) :
      actionTerm (expMul (aC S) A V) i j x - actionTerm V i j x -
          (actionTerm (expMul (aC S) A V') i j x - actionTerm V' i j x) =
        actionTerm (expMul (aC S) B V) i j x - actionTerm V i j x -
          (actionTerm (expMul (aC S) B V') i j x - actionTerm V' i j x) := by
    by_cases hin : PlaqIn (D[Ω]) i j x
    · have he := continuation_plaq_agree (D[Ω]) V V' hV hin
      have hPla := support_plaq_local S V V' i j x he
      have hMoved (X : Forms) : plaq (expMul (aC S) X V) i j x = plaq (expMul (aC S) X V') i j x := by
        apply support_plaq_local S
        intro b hb
        simp only [expMul, he b hb]
      simp only [actionTerm, hPla, hMoved A, hMoved B, sub_self]
    · have he (b : Fin 4 × Fine) (hb : b ∈ supportPlaquetteLinks S i j x) : A b.1 b.2 = B b.1 b.2 := by
        by_cases hd : b.2 ∈ bondsOf (D[Ω]) b.1
        · exact hE b.1 b.2 ⟨hd, i, j, hij.ne, x, hb, hin⟩
        · rw [continuation_form_zero_off hG (D[Ω]) A hA _ _ hd,
            continuation_form_zero_off hG (D[Ω]) B hB _ _ hd]
      have hMoved (W : Cfg) : plaq (expMul (aC S) A W) i j x = plaq (expMul (aC S) B W) i j x := by
        apply support_plaq_local S
        intro b hb
        simp only [expMul, he b hb]
      simp only [actionTerm, hMoved V, hMoved V']
  unfold action
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [ite_eq_left hij]
    exact ht i j x hij
  · simp only [ite_eq_right hij, sub_self]

private theorem continuation_actual_current_agree (hG : G.LieInput) (Ω : Set Torus)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (i : Fin 4) (x : Fine) (hx : x ∈ bondsOf (D[Ω]) i)
    (hE : (i, x) ∉ retainedContinuationBoundary Ω) :
    current (aC S) hG V i x = current (aC S) hG V' i x := by
  have hInside : SupportCont.Six (PlaqIn (D[Ω])) i x := by
    intro κ hκ
    constructor
    · by_contra he
      exact hE ⟨hx, κ, i, hκ, x, by simp [supportPlaquetteLinks], he⟩
    · by_contra he
      have hl : (i, x) ∈ supportPlaquetteLinks S κ i (x - unit _ κ) := by
        simp [supportPlaquetteLinks, sub_add_cancel]
      exact hE ⟨hx, κ, i, hκ, x - unit _ κ, hl, he⟩
  have hl := (supportCurrentLinks_inside S (D[Ω]) i x).mpr hInside
  exact support_current_local S hG V V' i x fun b hb => hV b.1 b.2 (hl hb)

private theorem continuation_hessian_quadratic_boundary_cut (hG : G.LieInput) (Ω : Set Torus)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (A B : Forms) (hA : piF1 hG (D[Ω]) A = A) (hB : piF1 hG (D[Ω]) B = B)
    (hE : ∀ i x, (i, x) ∈ retainedContinuationBoundary Ω → A i x = B i x) :
    pairForm1 (aC S) A (hessOp (aC S) hG V A) -
        pairForm1 (aC S) A (hessOp (aC S) hG V' A) =
      pairForm1 (aC S) B (hessOp (aC S) hG V B) -
        pairForm1 (aC S) B (hessOp (aC S) hG V' B) := by
  let P := piF1 hG (D[Ω])
  let b := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let H := hessLin (aC S) hG (aC_ne S) V - hessLin (aC S) hG (aC_ne S) V'
  let δ := A - B
  have hδ : P δ = δ := by dsimp only [δ]; rw [map_sub, hA, hB]
  have hZero (i : Fin 4) (x : Fine) (hx : (i, x) ∈ retainedContinuationBoundary Ω) : δ i x = 0 :=
    sub_eq_zero.mpr (hE i x hx)
  have hδH (Y : Forms) : b δ (H Y) = 0 := by
    have h := continuation_hessian_pairing hG Ω V V' hV Y δ hδ hZero
    simp only [H, LinearMap.sub_apply, map_sub]
    exact sub_eq_zero.mpr h
  have hLin (W : Cfg) (J : Forms) :
      hessLin (aC S) hG (aC_ne S) W J = hessOp (aC S) hG W J := rfl
  have hSym (U W : Forms) (hu : P U = U) (hw : P W = W) : b U (H W) = b W (H U) := by
    have hl (Y : Forms) (hY : P Y = Y) : ∀ i x, Y i x ∈ G.lieC :=
      hY ▸ QLieC.piF1_mem hG (D[Ω]) Y
    simp only [H, LinearMap.sub_apply, hLin, map_sub, b, pairForm1_apply]
    rw [pair1_hessOp_symm (aC S) hG (aC_ne S) V (hl U hu) (hl W hw),
      pair1_hessOp_symm (aC S) hG (aC_ne S) V' (hl U hu) (hl W hw)]
  have hSum : B + δ = A := by dsimp only [δ]; abel
  have hFirst : b A (H A) = b B (H A) := by
    calc
      b A (H A) = b (B + δ) (H A) := congrArg (fun Z => b Z (H A)) hSum.symm
      _ = b B (H A) + b δ (H A) := by rw [map_add, LinearMap.add_apply]
      _ = _ := by rw [hδH, add_zero]
  have hSecond : b B (H A) = b B (H B) := by
    calc
      b B (H A) = b B (H (B + δ)) := congrArg (fun Z => b B (H Z)) hSum.symm
      _ = b B (H B) + b B (H δ) := by rw [map_add, map_add]
      _ = _ := by rw [hSym B δ hB hδ, hδH, add_zero]
  simpa only [b, H, LinearMap.sub_apply, hLin, map_sub] using hFirst.trans hSecond

/-- The cubic action remainder changes only with the boundary
values of a physical perturbation. -/
theorem retained_continuation_V0_boundary (hG : G.LieInput) (Ω : Set Torus)
    (V V' : Cfg) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (A B : Forms) (hA : piF1 hG (D[Ω]) A = A) (hB : piF1 hG (D[Ω]) B = B)
    (hE : ∀ i x, (i, x) ∈ retainedContinuationBoundary Ω → A i x = B i x) :
    V0 (aC S) hG V A - V0 (aC S) hG V' A = V0 (aC S) hG V B - V0 (aC S) hG V' B := by
  let P := piF1 hG (D[Ω])
  let J := current (aC S) hG V
  let J' := current (aC S) hG V'
  let δ := A - B
  have hδ : P δ = δ := by dsimp only [δ]; rw [map_sub, hA, hB]
  have hZero (i : Fin 4) (x : Fine) (hx : (i, x) ∈ retainedContinuationBoundary Ω) : δ i x = 0 :=
    sub_eq_zero.mpr (hE i x hx)
  have hCurrent := continuation_current_pairing hG Ω J J' δ
    (continuation_actual_current_agree hG Ω V V' hV) hδ hZero
  have hCurrent' : pairForm1 (aC S) A J - pairForm1 (aC S) A J' =
      pairForm1 (aC S) B J - pairForm1 (aC S) B J' := by
    rw [pairForm1_symm _ J δ, pairForm1_symm _ J' δ] at hCurrent
    simp only [δ, map_sub, LinearMap.sub_apply] at hCurrent
    linear_combination hCurrent
  have hHess := continuation_hessian_quadratic_boundary_cut hG Ω V V' hV A B hA hB hE
  have hAction := continuation_action_difference hG Ω V V' hV A B hA hB hE
  rw [pairForm1_apply, pairForm1_apply, pairForm1_apply, pairForm1_apply] at hHess hCurrent'
  unfold V0
  change (action (expMul (aC S) A V) - action V - pair1 (aC S) A J -
        1/2 * pair1 (aC S) A (hessOp (aC S) hG V A)) -
      (action (expMul (aC S) A V') - action V' - pair1 (aC S) A J' -
        1/2 * pair1 (aC S) A (hessOp (aC S) hG V' A)) =
    (action (expMul (aC S) B V) - action V - pair1 (aC S) B J -
        1/2 * pair1 (aC S) B (hessOp (aC S) hG V B)) -
      (action (expMul (aC S) B V') - action V' - pair1 (aC S) B J' -
        1/2 * pair1 (aC S) B (hessOp (aC S) hG V' B))
  linear_combination hAction - hCurrent' - (1 / 2 : ℂ) * hHess

private theorem continuation_Hpi_zero_boundary_rows (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (V : Cfg) (J : Forms) (hData : RetainedNestedDirichletPairData hG Ω V J)
    (ν : Rows[Ω]) (hν : ∀ c : retainedLayerBonds S Ω, c.val.scale = 0 → ν c = 0) :
    ∀ i x, (i, x) ∈ retainedContinuationBoundary Ω → retainedLinearisingHpi hG Ω V J ν i x = 0 := by
  have hZero (c : LBond S) (hc : c.scale = 0) : extendLayerData S ν c = 0 := by
    by_cases he : c ∈ retainedLayerBonds S Ω
    · simpa only [extendLayerData, dite_eq_left he] using hν ⟨c, he⟩ hc
    · exact extendLayerData_zero S ν he
  have h := continuation_Hpi_zero_boundary hG Ω hWide V J hData (extendLayerData S ν) hZero
  simpa only [retainedLinearisingHpi, LinearMap.comp_apply, retainedLayerExtendL_eq] using h

set_option maxRecDepth 4096 in
/-- The potential difference factors through the boundary values
of the input of the common linearising transformation. -/
theorem retained_continuation_potential_boundary (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (V V' : Cfg) (J J' : Forms)
    (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (hJ : ∀ i x, x ∈ bondsOf (D[Ω]) i → (i, x) ∉ retainedContinuationBoundary Ω → J i x = J' i x)
    (hData : RetainedNestedDirichletPairData hG Ω V J)
    (hH : dirichletHpi hG Ω V J = dirichletHpi hG Ω V' J')
    (hC₂ : C2 S (fun _ => True) logM V = C2 S (fun _ => True) logM V')
    (C C' : Forms → Rows[Ω]) (A : Forms) (hA : piF1 hG (D[Ω]) A = A)
    (hD : C A = C' A) (hDzero : ∀ c : retainedLayerBonds S Ω, c.val.scale = 0 → C A c = 0) :
    retainedPotential hG Ω V J C A - retainedPotential hG Ω V' J' C' A =
      V0 (aC S) hG V (continuationBoundaryCutL Ω A) -
        V0 (aC S) hG V' (continuationBoundaryCutL Ω A) := by
  let P := piF1 hG (D[Ω])
  let B := pair1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let H := retainedLinearisingHpi hG Ω V J
  let H' := retainedLinearisingHpi hG Ω V' J'
  let K := retainedConstraintQuadratic Ω V A A
  let K' := retainedConstraintQuadratic Ω V' A A
  let u := H (C A)
  let u₃ := H (C A - K)
  let X := A - u
  let Z := continuationBoundaryCutL Ω A
  have hH' : H = H' := by
    unfold H H' retainedLinearisingHpi
    rw [hH]
  have hK : K = K' := by
    unfold K K' retainedConstraintQuadratic
    rw [hC₂]
  have hu : P u = u := P_cinv (piF1_idem hG (D[Ω])) _
  have hu₃ : P u₃ = u₃ := P_cinv (piF1_idem hG (D[Ω])) _
  have hZero := continuation_Hpi_zero_boundary_rows hG Ω hWide V J hData (C A) hDzero
  have hZero₃ := continuation_Hpi_zero_boundary_rows hG Ω hWide V J hData (C A - K)
    (fun c hc => by
      change C A c - C2 S (fun _ => True) logM V A A c.val = 0
      rw [hDzero c hc, retained_nested_quadratic_zero_scale V A A c.val hc, sub_self])
  have hCurr : B u₃ J = B u₃ J' := by
    have e := continuation_current_pairing hG Ω J J' u₃ hJ hu₃ hZero₃
    rw [pairForm1_symm _ J u₃, pairForm1_symm _ J' u₃, pairForm1_apply, pairForm1_apply] at e
    exact e
  have hQuad : B u (hessOp (aC S) hG V u) = B u (hessOp (aC S) hG V' u) := by
    have h := continuation_hessian_pairing hG Ω V V' hV u u hu hZero
    rwa [pairForm1_apply, pairForm1_apply] at h
  have hCross : B A (hessOp (aC S) hG V u) = B A (hessOp (aC S) hG V' u) := by
    have hLieA : ∀ i x, A i x ∈ G.lieC := hA ▸ QLieC.piF1_mem hG (D[Ω]) A
    have hLiu : ∀ i x, u i x ∈ G.lieC := hu ▸ QLieC.piF1_mem hG (D[Ω]) u
    change pair1 (aC S) A (hessOp (aC S) hG V u) = pair1 (aC S) A (hessOp (aC S) hG V' u)
    rw [pair1_hessOp_symm (aC S) hG (aC_ne S) V hLieA hLiu,
      pair1_hessOp_symm (aC S) hG (aC_ne S) V' hLieA hLiu]
    exact (continuation_hessian_pairing hG Ω V V' hV A u hu hZero)
  have hX : P X = X := by dsimp only [X]; rw [map_sub, hA, hu]
  have hZ : P Z = Z := continuation_boundary_cut_supported hG Ω A hA
  have hBoundary (i : Fin 4) (x : Fine) (hx : (i, x) ∈ retainedContinuationBoundary Ω) :
      X i x = Z i x := by
    have h₀ : u i x = 0 := hZero i x hx
    change A i x - u i x = continuationBoundaryCutL Ω A i x
    rw [continuation_boundary_cut_apply, ite_eq_left hx, h₀, sub_zero]
  have hV₀ := retained_continuation_V0_boundary hG Ω V V' hV X Z hX hZ hBoundary
  have hPot :
      retainedPotential hG Ω V J C A =
        -B u₃ J - B A (hessOp (aC S) hG V u) +
          (1 / 2 : ℂ) * B u (hessOp (aC S) hG V u) + V0 (aC S) hG V X := rfl
  have hPot' :
      retainedPotential hG Ω V' J' C' A =
        -B u₃ J' - B A (hessOp (aC S) hG V' u) +
          (1 / 2 : ℂ) * B u (hessOp (aC S) hG V' u) + V0 (aC S) hG V' X := by
    change Vpot (aC S) hG V' J' H' C' (fun W => C' W - retainedConstraintQuadratic Ω V' W W)
      (hessOp (aC S) hG V') A = _
    unfold Vpot
    change -B (H' (C' A - K')) J' - B A (hessOp (aC S) hG V' (H' (C' A))) +
        (1 / 2 : ℂ) * B (H' (C' A)) (hessOp (aC S) hG V' (H' (C' A))) +
        V0 (aC S) hG V' (A - H' (C' A)) = _
    rw [← hH', ← hD, ← hK]
  rw [hPot, hPot', hCurr, hCross, hQuad]
  linear_combination hV₀

private theorem continuation_potential_analytic (hG : G.LieInput) (Ω : Set Torus)
    (V : Cfg) (J : Forms) (C : Forms → Rows[Ω]) {B θ c₄ κ κ' : ℝ}
    (hC : RetainedLinearisingPairAt Ω V (retainedLinearisingHpi hG Ω V J) B θ c₄ κ κ' C)
    (a : Lie[hG]) (ha : landauValueNorm (fun _ => 1) (-1) a.val ≤ retainedLinearisingRadius S.L c₄ κ κ' B) :
    AnalyticAt ℂ (fun x : Lie[hG] => retainedPotential hG Ω V J C x.val) a := by
  have h := (hC.analytic a.val ha).comp ((lieForms hG).subtypeL.analyticAt a)
  exact retainedPotential_Vpot_analytic hG Ω V J (retainedLinearisingHpi hG Ω V J)
    C (hessLin (aC S) hG (aC_ne S) V) h

set_option maxRecDepth 4096 in
private theorem continuation_boundary_gradient (hG : G.LieInput) (Ω : Set Torus)
    (V V' : Cfg) (J J' : Forms) (C C' : Forms → Rows[Ω]) {B θ c₄ κ κ' : ℝ}
    (hC : RetainedLinearisingPairAt Ω V (retainedLinearisingHpi hG Ω V J) B θ c₄ κ κ' C)
    (hC' : RetainedLinearisingPairAt Ω V' (retainedLinearisingHpi hG Ω V' J') B θ c₄ κ κ' C') :
    let r := retainedLinearisingRadius S.L c₄ κ κ' B
    0 < r →
    (∀ A : Forms, piF1 hG (D[Ω]) A = A → landauValueNorm (fun _ => 1) (-1) A ≤ r →
      retainedPotential hG Ω V J C A - retainedPotential hG Ω V' J' C' A =
        V0 (aC S) hG V (continuationBoundaryCutL Ω A) -
          V0 (aC S) hG V' (continuationBoundaryCutL Ω A)) →
    ∀ A : Forms, piF1 hG (D[Ω]) A = A → landauValueNorm (fun _ => 1) (-1) A ≤ r →
      RetainedContinuationBoundarySupport Ω
        (continuationGradient hG Ω V J C A - continuationGradient hG Ω V' J' C' A) := by
  intro r hr hBoundary A hA hNorm
  let P := piF1 hG (D[Ω])
  let E := Space[hG,Ω]
  let a : E := ⟨A, ⟨A, hA⟩⟩
  let I : E →L[ℂ] Lie[hG] := (retainedLieProjection hG).comp E.subtypeL
  let L : E →L[ℂ] Forms := (continuationBoundaryCutL Ω ∘ₗ E.subtype).toContinuousLinearMap
  let e : Set E := {x | landauValueNorm (fun _ => 1) (-1) x.val ≤ r}
  let f (x : Lie[hG]) := retainedPotential hG Ω V J C x.val
  let f' (x : Lie[hG]) := retainedPotential hG Ω V' J' C' x.val
  let g (z : Forms) := V0 (aC S) hG V z - V0 (aC S) hG V' z
  have hSupp (x : E) : P x.val = x.val := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy, piF1_idem]
  have hI (x : E) : (I x).val = x.val := by
    have hl : x.val ∈ Lie[hG] := hSupp x ▸ QLieC.piF1_mem hG (D[Ω]) x.val
    let y : Lie[hG] := ⟨x.val, hl⟩
    exact congrArg Subtype.val (retainedLieProjection_self hG y)
  have hEq : Set.EqOn (fun x : E => f (I x) - f' (I x)) (fun x => g (L x)) e := by
    intro x hx
    dsimp only [f, f']
    rw [hI]
    exact hBoundary x.val (hSupp x) hx
  have hNormI : landauValueNorm (fun _ => 1) (-1) (I a).val ≤ r := by rw [hI]; exact hNorm
  have hf : AnalyticAt ℂ f (I a) := continuation_potential_analytic hG Ω V J C hC (I a) hNormI
  have hf' : AnalyticAt ℂ f' (I a) := continuation_potential_analytic hG Ω V' J' C' hC' (I a) hNormI
  have hg : AnalyticAt ℂ g (L a) :=
    (analyticAt_V0 (aC S) hG (aC_ne S) V (L a)).sub (analyticAt_V0 (aC S) hG (aC_ne S) V' (L a))
  have hLeft : HasFDerivAt (fun x : E => f (I x) - f' (I x))
      ((fderiv ℂ f (I a)).comp I - (fderiv ℂ f' (I a)).comp I) a :=
    (hf.differentiableAt.hasFDerivAt.comp a I.hasFDerivAt).sub
      (hf'.differentiableAt.hasFDerivAt.comp a I.hasFDerivAt)
  have hRight : HasFDerivAt (fun x : E => g (L x)) ((fderiv ℂ g (L a)).comp L) a :=
    hg.differentiableAt.hasFDerivAt.comp a L.hasFDerivAt
  have hUnique : UniqueDiffOn ℂ e := retained_linearising_ball_unique_diff E hr
  have hDeriv := hUnique.eq (show a ∈ e from hNorm)
    (hLeft.hasFDerivWithinAt.congr' hEq.symm hNorm) hRight.hasFDerivWithinAt
  let N₁ := retainedPotentialGradient hG f (I a)
  let N₂ := retainedPotentialGradient hG f' (I a)
  change RetainedContinuationBoundarySupport Ω (P N₁ - P N₂)
  rw [← map_sub]
  apply continuation_boundary_support_of_pairing hG Ω
  intro Y hY hZero
  let y : E := ⟨Y, ⟨Y, hY⟩⟩
  have hLy : L y = 0 := by
    funext i x
    change continuationBoundaryCutL Ω Y i x = 0
    rw [continuation_boundary_cut_apply]
    split_ifs with hx
    · exact hZero i x hx
    · rfl
  have hD₀ := DFunLike.congr_fun hDeriv y
  change fderiv ℂ f (I a) (I y) - fderiv ℂ f' (I a) (I y) = fderiv ℂ g (L a) (L y) at hD₀
  rw [hLy, map_zero] at hD₀
  have hPair (q : Lie[hG] → ℂ) :
      pairForm1 (aC S) Y (retainedPotentialGradient hG q (I a)) = fderiv ℂ q (I a) (I y) := by
    let Λ := (fderiv ℂ q (I a)).comp (retainedLieProjection hG)
    have h := retainedPotential_gradRep_pair hG Λ (I y)
    change pairForm1 (aC S) (I y).val (retainedPotentialGradient hG q (I a)) =
      fderiv ℂ q (I a) (retainedLieProjection hG (I y).val) at h
    rw [retainedLieProjection_self hG (I y), hI y] at h
    exact h
  change pairForm1 (aC S) Y (N₁ - N₂) = 0
  rw [map_sub, show pairForm1 (aC S) Y N₁ = _ from hPair f,
    show pairForm1 (aC S) Y N₂ = _ from hPair f']
  exact hD₀

/-- The relative-average fixed point and transformation agree, and
the gradient difference is confined to the boundary. -/
theorem retained_continuation_linearising (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (hm : 2 ≤ S.mM) (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (V V' : Cfg) (J J' : Forms) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (hJ : ∀ i x, x ∈ bondsOf (D[Ω]) i → (i, x) ∉ retainedContinuationBoundary Ω → J i x = J' i x)
    (hData : RetainedNestedDirichletPairData hG Ω V J)
    (hOps : RetainedContinuationOperatorsAt hG Ω V V' J J')
    {B θ c₄ κ κ' : ℝ} (C C' : Forms → Rows[Ω])
    (hC : RetainedLinearisingPairAt Ω V (retainedLinearisingHpi hG Ω V J) B θ c₄ κ κ' C)
    (hC' : RetainedLinearisingPairAt Ω V' (retainedLinearisingHpi hG Ω V' J') B θ c₄ κ κ' C')
    (hr : 0 < retainedLinearisingRadius S.L c₄ κ κ' B) :
    RetainedContinuationLinearisingAt hG Ω V V' J J' (retainedLinearisingRadius S.L c₄ κ κ' B) C C' := by
  have hH := hOps.2.2.2.2.1
  have hR := retained_continuation_remainder Ω hWide hm hRM V V' hV hOps.1
  have hEq := continuation_linearising_equality hG Ω V V' J J' C C' hH hR hC hC'
  have hFine := (retained_landau_wide_domain_conditions Ω hWide).1
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hC₂ := retained_pair_quadratic_average_locality_of_bonds (D[Ω]) V V' hFine hRM' (hn_of_mM S hm)
    (fun i x hx hx' => hV i x ⟨hx, hx'⟩)
  have hGrad := continuation_boundary_gradient hG Ω V V' J J' C C' hC hC' hr fun A hA hSize =>
    retained_continuation_potential_boundary hG Ω hWide V V' J J' hV hJ hData hH hC₂ C C' A hA
      (hEq A hSize).1 (hC.zero_layer A hSize)
  intro A hA hSize
  exact ⟨(hEq A hSize).1, (hEq A hSize).2, hGrad A hA hSize⟩

/-- The projected second Green kills any source whose physical
compression is supported on the boundary bonds. -/
theorem retained_continuation_boundary_source_zero (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (V : Cfg) (J f : Forms)
    (hData : RetainedNestedDirichletPairData hG Ω V J)
    (hf : RetainedContinuationBoundarySupport Ω (piF1 hG (D[Ω]) f)) :
    retainedSecondProjectedGreen hG Ω V J f = 0 := by
  let T := dirichletGcOperator hG Ω V J
  have hPrec (u : Forms) (_ : piF1 hG (D[Ω]) u = u) :
      RetainedContinuationBoundarySupport Ω (piF1 hG (D[Ω]) (T u - T u)) := by
    rw [sub_self, map_zero]
    exact fun _ _ _ => rfl
  have hSrc : RetainedContinuationBoundarySupport Ω (piF1 hG (D[Ω]) (f - 0)) := by
    rw [sub_zero]
    exact hf
  have h := continuation_constrained_response_eq hG Ω hWide V V rfl T T 0 f 0
    hData.second hData.second hData.secondLayer hData.secondLayer
      hData.vectorAverage hData.vectorAverage hPrec hSrc
  simpa only [retainedNestedConstrainedResponse, retainedSecondProjectedGreen, dirichletGc, T,
    zero_sub, map_neg, sub_eq_add_neg, zero_add, sub_self, map_zero, neg_zero,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply] using h

private theorem continuation_fixed_map_eq (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (V V' : Cfg) (J J' : Forms)
    (hData : RetainedNestedDirichletPairData hG Ω V J)
    (hOps : RetainedContinuationOperatorsAt hG Ω V V' J J')
    (C C' : Forms → Rows[Ω]) {r : ℝ}
    (hLin : RetainedContinuationLinearisingAt hG Ω V V' J J' r C C')
    (B f A : Forms) (hB : piF1 hG (D[Ω]) B = B) (hA : piF1 hG (D[Ω]) A = A)
    (hab : landauValueNorm (fun _ => 1) (-1) (A + B) ≤ r) :
    retainedNestedDirichletFixedMap hG Ω V J C B f A =
      retainedNestedDirichletFixedMap hG Ω V' J' C' B f A := by
  let P := piF1 hG (D[Ω])
  let F := retainedSecondProjectedGreen hG Ω V J
  let N₁ := continuationGradient hG Ω V J C (A + B)
  let N₂ := continuationGradient hG Ω V' J' C' (A + B)
  have hSupp : P (A + B) = A + B := by rw [map_add, hA, hB]
  have hGrad : RetainedContinuationBoundarySupport Ω (N₁ - N₂) :=
    (hLin (A + B) hSupp hab).2.2
  have hpN : P (N₁ - N₂) = N₁ - N₂ := by
    unfold N₁ N₂ continuationGradient
    change P (P _ - P _) = P _ - P _
    rw [map_sub, piF1_idem, piF1_idem]
  have hZero := retained_continuation_boundary_source_zero hG Ω hWide V J (N₁ - N₂) hData
    (by rw [hpN]; exact hGrad)
  have hSame : F N₁ = F N₂ := by
    change F (N₁ - N₂) = 0 at hZero
    rwa [map_sub, sub_eq_zero] at hZero
  obtain ⟨_, _, _, _, _, _, _, hGreenEq, _, hΔ, _⟩ := hOps
  unfold retainedNestedDirichletFixedMap
  dsimp only
  change (-f) + F (dirichletDelta2 hG Ω V J B) - F N₁ =
    (-f) + retainedSecondProjectedGreen hG Ω V' J' (dirichletDelta2 hG Ω V' J' B) -
      retainedSecondProjectedGreen hG Ω V' J' N₂
  rw [← hGreenEq, ← hΔ]
  exact congrArg (fun x => (-f) + F (dirichletDelta2 hG Ω V J B) - x) hSame

private theorem continuation_value_sum (Ω : Set Torus) (V : Cfg) (a : ℝ) (A B : Forms)
    (ha : retainedDirichletFieldNorm Ω V A ≤ a) (hb : retainedDirichletFieldNorm Ω V B ≤ a) :
    landauValueNorm (fun _ => 1) (-1) (A + B) ≤ 2 * a := by
  have hA : landauValueNorm (fun _ => 1) (-1) A ≤ a := (le_max_left _ _).trans ha
  have hB : landauValueNorm (fun _ => 1) (-1) B ≤ a := (le_max_left _ _).trans hb
  have h := norm_add_le (retainedLinearisingFineScale S A) (retainedLinearisingFineScale S B)
  rw [← map_add, retainedLinearisingFineScale_norm, retainedLinearisingFineScale_norm,
    retainedLinearisingFineScale_norm] at h
  exact h.trans ((add_le_add hA hB).trans_eq (by ring))

set_option maxRecDepth 4096 in
/-- The two actual fixed points satisfy the same equation on the
same Dirichlet ball. -/
theorem retained_continuation_fixed_point (hG : G.LieInput) (Ω : Set Torus) (hWide : S.IsWide Ω)
    (V V' : Cfg) (J J' : Forms) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (hData : RetainedNestedDirichletPairData hG Ω V J)
    (hOps : RetainedContinuationOperatorsAt hG Ω V V' J J')
    (C C' : Forms → Rows[Ω]) (F F' : Forms → Forms → Forms) {a r : ℝ} (har : 2 * a ≤ r)
    (hLin : RetainedContinuationLinearisingAt hG Ω V V' J J' r C C')
    (hFixed : RetainedContinuationFixedPointData hG Ω V J a C F)
    (hFixed' : RetainedContinuationFixedPointData hG Ω V' J' a C' F')
    (B f : Forms) (hB : piF1 hG (D[Ω]) B = B) (hf : piF1 hG (D[Ω]) f = f)
    (hnB : retainedDirichletFieldNorm Ω V B ≤ a) (hnf : retainedDirichletFieldNorm Ω V f ≤ a / 4) :
    F B f = F' B f := by
  unfold RetainedContinuationFixedPointData at hFixed hFixed'
  dsimp only at hFixed hFixed'
  obtain ⟨hS, hn, hEq, _⟩ := hFixed B f hB hf hnB hnf
  have hNorm (A : Forms) (hA : piF1 hG (D[Ω]) A = A) :
      retainedDirichletFieldNorm Ω V A = retainedDirichletFieldNorm Ω V' A :=
    retained_continuation_field_norm hG Ω V V' hV A hA
  have hEq' := continuation_fixed_map_eq hG Ω hWide V V' J J' hData hOps C C' hLin
    B f (F B f) hB hS ((continuation_value_sum Ω V a _ _ hn hnB).trans har)
  have hnB' : retainedDirichletFieldNorm Ω V' B ≤ a := by rw [← hNorm B hB]; exact hnB
  have hnf' : retainedDirichletFieldNorm Ω V' f ≤ a / 4 := by rw [← hNorm f hf]; exact hnf
  have hn' : retainedDirichletFieldNorm Ω V' (F B f) ≤ a := by rw [← hNorm (F B f) hS]; exact hn
  obtain ⟨_, _, _, hUnique⟩ := hFixed' B f hB hf hnB' hnf'
  exact hUnique (F B f) hS hn' (hEq'.symm.trans hEq)

set_option maxRecDepth 4096 in
private theorem continuation_original_fixed_point (hG : G.LieInput) (Ω : Set Torus) (hWide : S.IsWide Ω)
    (V V' : Cfg) (J J' : Forms) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (hData : RetainedNestedDirichletPairData hG Ω V J)
    (hOps : RetainedContinuationOperatorsAt hG Ω V V' J J')
    (C C' : Forms → Rows[Ω]) (F F' : Forms → Forms) {a r : ℝ} (har : 2 * a ≤ r)
    (hLin : RetainedContinuationLinearisingAt hG Ω V V' J J' r C C')
    (hFixed : RetainedContinuationOriginalFixedPointData hG Ω V J a C F)
    (hFixed' : RetainedContinuationOriginalFixedPointData hG Ω V' J' a C' F')
    (B : Forms) (hB : piF1 hG (D[Ω]) B = B)
    (hnB : retainedDirichletFieldNorm Ω V B ≤ a) :
    F B = F' B := by
  let f := retainedSecondProjectedGreen hG Ω V J J
  let f' := retainedSecondProjectedGreen hG Ω V' J' J'
  have hf : f = f' := hOps.2.2.2.2.2.2.2.2.2.2
  unfold RetainedContinuationOriginalFixedPointData at hFixed hFixed'
  dsimp only at hFixed hFixed'
  obtain ⟨hS, hn, hEq, _⟩ := hFixed B hB hnB
  have hNorm (A : Forms) (hA : piF1 hG (D[Ω]) A = A) :
      retainedDirichletFieldNorm Ω V A = retainedDirichletFieldNorm Ω V' A :=
    retained_continuation_field_norm hG Ω V V' hV A hA
  let M (g : Forms) := retainedNestedDirichletFixedMap hG Ω V J C B g (F B)
  let M' (g : Forms) := retainedNestedDirichletFixedMap hG Ω V' J' C' B g (F B)
  have hMaps : M f = M' f :=
    continuation_fixed_map_eq hG Ω hWide V V' J J' hData hOps C C' hLin
      B f (F B) hB hS ((continuation_value_sum Ω V a (F B) B hn hnB).trans har)
  have hRight : M' f' = F B :=
    (congrArg M' hf.symm).trans (hMaps.symm.trans hEq)
  have hnB' : retainedDirichletFieldNorm Ω V' B ≤ a := by rw [← hNorm B hB]; exact hnB
  have hn' : retainedDirichletFieldNorm Ω V' (F B) ≤ a := by rw [← hNorm (F B) hS]; exact hn
  obtain ⟨_, _, _, hUnique⟩ := hFixed' B hB hnB'
  exact hUnique (F B) hS hn' hRight

private theorem continuation_reconstruct (hG : G.LieInput) (Ω : Set Torus)
    (V V' : Cfg) (J J' : Forms) (hOps : RetainedContinuationOperatorsAt hG Ω V V' J J')
    (C C' : Forms → Rows[Ω]) (F F' : Forms → Forms → Forms) {r : ℝ}
    (hLin : RetainedContinuationLinearisingAt hG Ω V V' J J' r C C')
    (μ : LBond S → Mat) (f f' : Forms) (A : Forms)
    (hA : piF1 hG (D[Ω]) A = A)
    (hSize : landauValueNorm (fun _ => 1) (-1) (A + dirichletH0 hG Ω V μ) ≤ r)
    (hF : F (dirichletH0 hG Ω V μ) f = A)
    (hF' : F' (dirichletH0 hG Ω V μ) f' = A) :
    continuationSolution hG Ω V J C F μ f = continuationSolution hG Ω V' J' C' F' μ f' := by
  have hH₀ := hOps.2.2.2.2.2.1
  let B := dirichletH0 hG Ω V μ
  have hB : piF1 hG (D[Ω]) B = B := P_cinv (piF1_idem hG (D[Ω])) _
  have hSum : piF1 hG (D[Ω]) (A + B) = A + B := by rw [map_add, hA, hB]
  have ht := (hLin (A + B) hSum hSize).2.1
  unfold continuationSolution
  dsimp only
  rw [← hH₀, hF, hF']
  exact ht

set_option maxRecDepth 4096 in
/-- All clauses of the continuation-independence lemma. The last
comparison uses the original Phi zero equation on its own ball. -/
theorem retained_continuation_independence (hG : G.LieInput) :
    RetainedContinuationIndependenceTheorem (S := S) hG := by
  intro Ω _ hWide hm hRM V V' J J' hV hJ hData hData'
  have hOps := retained_continuation_operators hG Ω hWide hm hRM V V' J J' hV hJ hData hData'
  refine ⟨hOps, ?_⟩
  intro B θ c₄ κ κ' C C' r₃ P n f₀ f₀' hr₃ hC hC'
  have hLin := retained_continuation_linearising hG Ω hWide hm hRM V V' J J' hV hJ hData.1
    hOps C C' hC hC' hr₃
  have hSource : f₀ = f₀' := hOps.2.2.2.2.2.2.2.2.2.2
  have hf₀ : P f₀ = f₀ := retained_nested_projected_green_supported hG Ω V J J
  have hH₀ (μ : LBond S → Mat) : P (dirichletH0 hG Ω V μ) = dirichletH0 hG Ω V μ :=
    P_cinv (piF1_idem hG (D[Ω])) _
  refine ⟨hLin, ?_, ?_⟩
  · intro a₅ F F' _ hRadius hFixed hFixed'
    have hFix := retained_continuation_fixed_point hG Ω hWide V V' J J' hV hData.1 hOps
      C C' F F' hRadius hLin hFixed hFixed'
    have hSolution (μ : LBond S → Mat) (f : Forms) (hf : P f = f)
        (hnB : n (dirichletH0 hG Ω V μ) ≤ a₅) (hnf : n f ≤ a₅ / 4) :
        continuationSolution hG Ω V J C F μ f = continuationSolution hG Ω V' J' C' F' μ f := by
      let U := dirichletH0 hG Ω V μ
      have hU := hH₀ μ
      have he := hFix U f hU hf hnB hnf
      obtain ⟨hu, hn, _⟩ := hFixed U f hU hf hnB hnf
      have hSize := (continuation_value_sum Ω V a₅ (F U f) U hn hnB).trans hRadius
      exact continuation_reconstruct hG Ω V V' J J' hOps C C' F F' hLin μ f f (F U f) hu hSize rfl he.symm
    refine ⟨hFix, hSolution, ?_⟩
    intro μ hB hF
    rw [← hSource]
    exact hSolution μ f₀ hf₀ hB hF
  · intro a₄ F F' _ hRadius hFixed hFixed' μ hB
    let U := dirichletH0 hG Ω V μ
    have hU := hH₀ μ
    have he := continuation_original_fixed_point hG Ω hWide V V' J J' hV hData.1
      hOps C C' F F' hRadius hLin hFixed hFixed' U hU hB
    obtain ⟨hu, hn, _⟩ := hFixed U hU hB
    have hSize := (continuation_value_sum Ω V a₄ (F U) U hn hB).trans hRadius
    exact continuation_reconstruct hG Ω V V' J J' hOps C C' (fun A _ => F A) (fun A _ => F' A)
      hLin μ f₀ f₀' (F U) hu hSize rfl he.symm

/-- The compressed norm is bounded by the ambient first-order norm. -/
theorem retained_dirichlet_field_norm_le (Ω : Set Torus) (V : Cfg) (A : Forms) :
    retainedDirichletFieldNorm Ω V A ≤ landauFieldNorm V (fun _ => 1) A := by
  apply max_le (le_max_left _ _)
  let w : Bp S → ℝ := fun _ => 1
  let g := fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (A i.2)
  change landauValueNorm w (-2) (fun i => (D[Ω]).indicator (g i)) ≤ landauFieldNorm V w A
  apply landauValueNorm_le
  intro i x
  by_cases hx : x ∈ D[Ω]
  · rw [Set.indicator_of_mem hx]
    exact (landauValue_sample_le w (-2) g i x).trans (le_max_right _ _)
  · rw [Set.indicator_of_notMem hx, norm_zero, mul_zero]
    exact landauFieldNorm_nonneg V w (fun _ => zero_le_one) A

private theorem continuation_projected_green_average_zero (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (V : Cfg) (J f : Forms) (hData : RetainedNestedDirichletPairData hG Ω V J) :
    Q[V] (retainedSecondProjectedGreen hG Ω V J f) = 0 := by
  let W := retainedSecondProjectedGreen hG Ω V J f
  let T := dirichletGcOperator hG Ω V J
  have hEq : retainedNestedConstrainedResponse hG Ω V T 0 f = W := by
    simp only [retainedNestedConstrainedResponse, W, retainedSecondProjectedGreen, dirichletGc, T,
      map_neg, sub_eq_add_neg, zero_add,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]
  have he := (retained_nested_response_equations hG Ω V T 0 f hData.second hData.secondLayer hData.vectorAverage).2.1
  rw [hEq] at he
  have hFine := (retained_landau_wide_domain_conditions Ω hWide).1
  have hP := retained_nested_projected_green_supported hG Ω V J f
  funext c
  by_cases hc : c ∈ retainedLayerBonds S Ω
  · exact (he ⟨c, hc⟩).trans
      (RelativeAverage.piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem)
  · exact retained_landau_Qseq_zero_off_layer hG Ω hRM hFine V W hP c hc

private theorem continuation_exterior_derivative_zero (Ω : Set Torus)
    (hWide : WideDom S (D[Ω])) (V V' : Cfg) (W : Forms)
    (hQ : Q[V] W = 0) (i j : Fin 4) (x : Fine) (hx : x ∉ D[Ω]) :
    Dfw (aC S) V' i (W j) x = 0 := by
  have hOut (z : Fine) (hz : Blocks.dinf x z ≤ 2) : z ∉ S.toDomSeq.Ω 1 := by
    intro h
    have hL : 2 ≤ 5 * S.L := by have := S.Lpos; omega
    exact hx (hWide x z (S.mem_toDomSeq_Ω.mp h) (hz.trans hL))
  have hZero (z : Fine) (h₀ : Blocks.dinf x z ≤ 2) (h₁ : Blocks.dinf x (z + unit _ j) ≤ 2) :
      W j z = 0 := by
    have h : (j, z) ∉ supportInteriorBonds S :=
      fun hz => hz.elim (hOut z h₀) (hOut (z + unit _ j) h₁)
    have he := support_Qseq_exterior S V W j z h
    rw [hQ] at he
    exact he.symm
  have hStep (k : Fin 4) (z : Fine) : Blocks.dinf z (z + unit _ k) ≤ 1 := by
    rw [Blocks.dinf_comm]
    exact dinf_add_unit z k
  have hPair : Blocks.dinf x (x + unit _ i + unit _ j) ≤ 2 :=
    (Blocks.dinf_triangle _ (x + unit _ i) _).trans
      (add_le_add (hStep i x) (hStep j (x + unit _ i)))
  have h₀ := hZero x (by rw [dinf_self'']; decide) ((hStep j x).trans (by decide))
  have h₁ := hZero (x + unit _ i) ((hStep i x).trans (by decide)) hPair
  simp [Dfw, h₀, h₁, Ad]

/-- An ambient norm can change only through the exterior differences
of the forcing term, since a constrained correction has no such
differences. -/
theorem retained_continuation_fixed_norm_compare (hG : G.LieInput) (Ω : Set Torus)
    (hWide : WideDom S (D[Ω])) (V V' : Cfg) (A f : Forms)
    (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (hA : piF1 hG (D[Ω]) A = A) (hQ : Q[V] (A + f) = 0) :
    landauFieldNorm V' (fun _ => 1) A ≤
      max (landauFieldNorm V (fun _ => 1) A) (landauFieldNorm V' (fun _ => 1) f) := by
  let w : Bp S → ℝ := fun _ => 1
  apply max_le
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · apply landauValueNorm_le
    intro i x
    by_cases hx : x ∈ D[Ω]
    · let d (j : Fin 4 × Fin 4) := (D[Ω]).indicator (Dfw (aC S) V' j.1 (A j.2))
      have hd : landauValueNorm w (-2) d ≤ landauFieldNorm V w A := by
        calc
          _ ≤ retainedDirichletFieldNorm Ω V' A := le_max_right _ _
          _ = retainedDirichletFieldNorm Ω V A := (retained_continuation_field_norm hG Ω V V' hV A hA).symm
          _ ≤ _ := retained_dirichlet_field_norm_le Ω V A
      have h := landauValue_sample_le w (-2) d i x
      change landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-2 : ℝ)) *
        ‖(D[Ω]).indicator (Dfw (aC S) V' i.1 (A i.2)) x‖ ≤ _ at h
      rw [Set.indicator_of_mem hx] at h
      exact h.trans (hd.trans (le_max_left _ _))
    · have hz := continuation_exterior_derivative_zero Ω hWide V V' (A + f) hQ i.1 i.2 x hx
      have he : Dfw (aC S) V' i.1 (A i.2) x + Dfw (aC S) V' i.1 (f i.2) x = 0 :=
        (Dfw_add'' (aC S) V' i.1 (A i.2) (f i.2) x).symm.trans hz
      change landauSiteWeight w x * vectorBlockSpacing S x ^ (-(-2 : ℝ)) *
        ‖Dfw (aC S) V' i.1 (A i.2) x‖ ≤ _
      rw [eq_neg_of_add_eq_zero_left he, norm_neg]
      exact (landauValue_sample_le w (-2) (fun c : Fin 4 × Fin 4 => Dfw (aC S) V' c.1 (f c.2)) i x).trans
        ((le_max_right _ _).trans (le_max_right _ _))

/-- The fixed points supplied by the ambient-norm formulation of
point 25 also agree wherever the two input balls apply. -/
theorem retained_continuation_ambient_fixed_point (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (V V' : Cfg) (J J' : Forms) (hV : ∀ i x, x ∈ bondsOf (D[Ω]) i → V i x = V' i x)
    (hData : RetainedNestedDirichletPairData hG Ω V J)
    (hOps : RetainedContinuationOperatorsAt hG Ω V V' J J')
    (C C' : Forms → Rows[Ω]) (F F' : Forms → Forms → Forms) {a r : ℝ} (ha : 0 ≤ a) (har : 2 * a ≤ r)
    (hLin : RetainedContinuationLinearisingAt hG Ω V V' J J' r C C')
    (hFixed : RetainedNestedDirichletFixedPointData hG Ω V J a C F)
    (hFixed' : RetainedNestedDirichletFixedPointData hG Ω V' J' a C' F')
    (B f : Forms) (hB : piF1 hG (D[Ω]) B = B) (hf : piF1 hG (D[Ω]) f = f)
    (hnB : landauFieldNorm V (fun _ => 1) B ≤ a) (hnf : landauFieldNorm V (fun _ => 1) f ≤ a / 4)
    (hnB' : landauFieldNorm V' (fun _ => 1) B ≤ a) (hnf' : landauFieldNorm V' (fun _ => 1) f ≤ a / 4) :
    F B f = F' B f := by
  let A := F B f
  let Gc := retainedSecondProjectedGreen hG Ω V J
  obtain ⟨hA, hAn, hEq, _⟩ := hFixed B f hB hf hnB hnf
  have hzero (g : Forms) : Q[V] (Gc g) = 0 :=
    continuation_projected_green_average_zero hG Ω hWide hRM V J g hData
  have hQ : Q[V] (A + f) = 0 := by
    let u := Gc (dirichletDelta2 hG Ω V J B)
    let v := Gc (continuationGradient hG Ω V J C (A + B))
    change (-f) + u - v = A at hEq
    have hAdd : A + f = u - v := by rw [← hEq]; abel
    rw [hAdd, map_sub, show Q[V] u = 0 from hzero _, show Q[V] v = 0 from hzero _, sub_self]
  have hNorm := retained_continuation_fixed_norm_compare hG Ω
    (retained_landau_wide_domain_conditions Ω hWide).1 V V' A f hV hA hQ
  have hAn' : landauFieldNorm V' (fun _ => 1) A ≤ a :=
    hNorm.trans (max_le hAn (hnf'.trans (by linarith only [ha])))
  have hSize := continuation_value_sum Ω V a A B
    ((retained_dirichlet_field_norm_le Ω V A).trans hAn)
    ((retained_dirichlet_field_norm_le Ω V B).trans hnB)
  have hSame := continuation_fixed_map_eq hG Ω hWide V V' J J' hData hOps C C' hLin B f A hB hA
    (hSize.trans har)
  obtain ⟨_, _, _, hUnique⟩ := hFixed' B f hB hf hnB' hnf'
  exact hUnique A hA hAn' (hSame.symm.trans hEq)

end

end CoreLean.WalkLocal
