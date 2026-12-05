import CoreLean.RetainedCubePairOperatorLocality
import CoreLean.RetainedPotential
import CoreLean.RetainedSupportGeometry
import CoreLean.BlockFormDirichletProjection
import CoreLean.RetainedTripleFixedPointStatement

/-! The operators of two nested wide Dirichlet domains at one pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  SFBounds PairConcrete CompressedInverse ConcretePairing BlockFormDirichlet Set
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Ω "]" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Space[" hG "," Ω "]" => retainedTripleFineSpace hG Ω
local notation "D[" Ω "]" => S.ef ⁻¹' Ω
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "data[" Ω "," V "," J "]" => retainedFunctionalData Ω V J
local notation "T[" hG "," Ω "," V "]" =>
  DeltaAD S hG (fun _ => True) logM V 1 (D[Ω]) (aC_ne S)

/-- Zero extension of the restriction of a fine source to the bonds
of a Dirichlet domain. -/
def retainedDirichletBondCut (Ω : Set Torus) (f : Forms) : Forms :=
  fun i => (bondsOf (D[Ω]) i).indicator (f i)

/-- A layer field supported on the retained rows. -/
def RetainedDirichletLayerSupport (Ω : Set Torus) (μ : LBond S → Mat) : Prop :=
  ∀ c ∉ retainedLayerBonds S Ω, μ c = 0

/-- The inverses of the actual retained operators and preservation of
their physical scalar and vector averaging spaces. -/
structure RetainedNestedDirichletPairData (hG : G.LieInput) (Ω : Set Torus) (V : Cfg) (J : Forms) : Prop where
  base : RetainedPropagatorInvertible hG Ω V
  first : IsUnit (ckern (piF1 hG (D[Ω]))
    (T[hG,Ω,V] - dirichletDeltaPi S hG (data[Ω,V,J])))
  second : IsUnit (ckern (piF1 hG (D[Ω])) (dirichletGcOperator hG Ω V J))
  baseLayer : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG) (retainedLayerGreenKernel hG (ΩD := Ω) V
    (GsD S hG (fun _ => True) logM V 1 (D[Ω]) (aC_ne S))))
  firstLayer : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG) (retainedLayerGreenKernel hG (ΩD := Ω) V
    (dirichletGpi S hG (data[Ω,V,J]))))
  secondLayer : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG) (retainedLayerGreenKernel hG (ΩD := Ω) V
    (dirichletGc hG Ω V J)))
  scalarAverage : ∀ f : Scalars, piF0 hG (D[Ω]) f = f →
    piB S hG (D[Ω]) (Qpseq S (fun _ => True) logM V f) =
      Qpseq S (fun _ => True) logM V f
  vectorAverage : ∀ A : Forms, piF1 hG (D[Ω]) A = A →
    ∀ c : retainedLayerBonds S Ω, Qseq S (fun _ => True) logM V A c.val ∈ G.lieC

/-- The transposes are formed with the physical fine and layer
pairings. The same notation applies to the two minimisers. -/
private def retainedNestedLayerTranspose
    (H : (LBond S → Mat) →ₗ[ℂ] Forms) (f : Forms) : LBond S → Mat :=
  transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N) H f

/-- The lift, transpose, covariance and precision identities of (i)
and (ii) for the actual physical operators. -/
def RetainedNestedDirichletOperatorsAt (hG : G.LieInput) (Ω Ω' : Set Torus)
    (V : Cfg) (J : Forms) : Prop :=
  let H := dirichletHpi hG Ω V J
  let H' := dirichletHpi hG Ω' V J
  let H₀ := dirichletH0 hG Ω V
  let H₀' := dirichletH0 hG Ω' V
  let P := piF1 hG (D[Ω])
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  (∀ μ : LBond S → Mat, RetainedDirichletLayerSupport Ω μ →
    H' μ = H μ ∧ H₀' μ = H₀ μ ∧ P (H μ) = H μ ∧ P (H₀ μ) = H₀ μ) ∧
  (∀ f : Forms, ∀ c ∈ retainedLayerBonds S Ω,
    retainedNestedLayerTranspose H₀' f c = retainedNestedLayerTranspose H₀ (retainedDirichletBondCut Ω f) c ∧
    retainedNestedLayerTranspose H' f c = retainedNestedLayerTranspose H (retainedDirichletBondCut Ω f) c) ∧
  (∀ f : Forms, retainedSecondProjectedGreen hG Ω' V J f =
    retainedSecondProjectedGreen hG Ω V J (retainedDirichletBondCut Ω f)) ∧
  ∀ A₁ A₂ : Forms, P A₁ = A₁ → P A₂ = A₂ →
    B A₂ (T[hG,Ω',V] A₁) = B A₂ (T[hG,Ω,V] A₁) ∧
    B A₂ (dirichletDeltaPi S hG (data[Ω',V,J]) A₁) =
      B A₂ (dirichletDeltaPi S hG (data[Ω,V,J]) A₁) ∧
    B A₂ (dirichletDelta2 hG Ω' V J A₁) = B A₂ (dirichletDelta2 hG Ω V J A₁)

def retainedNestedDirichletTransform (hG : G.LieInput) (Ω : Set Torus) (V : Cfg) (J : Forms)
    (C : Forms → Rows[Ω]) (A : Forms) : Forms :=
  A - retainedLinearisingHpi hG Ω V J (C A)

def retainedNestedDirichletGradient (hG : G.LieInput) (Ω : Set Torus) (V : Cfg) (J : Forms)
    (C : Forms → Rows[Ω]) (A : Forms) : Forms :=
  piF1 hG (D[Ω]) (retainedPotentialGradient hG
    (fun X => retainedPotential hG Ω V J C X.val) (retainedLieProjection hG A))

/-- The comparison of the actual linearising maps, potential and
physical gradient in (iii). -/
def RetainedNestedDirichletLinearisingAt (hG : G.LieInput) (Ω Ω' : Set Torus)
    (V : Cfg) (J : Forms) (r₃ : ℝ) (C : Forms → Rows[Ω]) (C' : Forms → Rows[Ω']) : Prop :=
  ∀ A : Forms, piF1 hG (D[Ω]) A = A → landauValueNorm (fun _ => 1) (-1) A ≤ r₃ →
    extendLayerData S (C' A) = extendLayerData S (C A) ∧
    RetainedDirichletLayerSupport Ω (extendLayerData S (C' A)) ∧
    retainedNestedDirichletTransform hG Ω' V J C' A =
      retainedNestedDirichletTransform hG Ω V J C A ∧
    retainedPotential hG Ω' V J C' A = retainedPotential hG Ω V J C A ∧
    retainedDirichletBondCut Ω (retainedNestedDirichletGradient hG Ω' V J C' A) =
      retainedNestedDirichletGradient hG Ω V J C A

/-- The fixed-point equation of the physical triple with the actual
second projected Green operator and potential. -/
def retainedNestedDirichletFixedMap (hG : G.LieInput) (Ω : Set Torus) (V : Cfg) (J : Forms)
    (C : Forms → Rows[Ω]) (B f A : Forms) : Forms :=
  let F := retainedSecondProjectedGreen hG Ω V J
  (-f) + F (dirichletDelta2 hG Ω V J B) - F (retainedNestedDirichletGradient hG Ω V J C (A + B))

/-- Only the supported fixed point and its uniqueness property are
needed from the physical triple fixed-point proposition. -/
def RetainedNestedDirichletFixedPointData (hG : G.LieInput) (Ω : Set Torus) (V : Cfg)
    (J : Forms) (a₅ : ℝ) (C : Forms → Rows[Ω]) (F : Forms → Forms → Forms) : Prop :=
  let P := piF1 hG (D[Ω])
  let n := landauFieldNorm V (fun _ => 1)
  ∀ B f : Forms, P B = B → P f = f → n B ≤ a₅ → n f ≤ a₅ / 4 →
    P (F B f) = F B f ∧ n (F B f) ≤ a₅ ∧
    retainedNestedDirichletFixedMap hG Ω V J C B f (F B f) = F B f ∧
    ∀ A : Forms, P A = A → n A ≤ a₅ →
      retainedNestedDirichletFixedMap hG Ω V J C B f A = A → A = F B f

def retainedNestedDirichletSolution (hG : G.LieInput) (Ω : Set Torus) (V : Cfg) (J : Forms)
    (C : Forms → Rows[Ω]) (F : Forms → Forms → Forms) (μ : LBond S → Mat) (f : Forms) : Forms :=
  let B := dirichletH0 hG Ω V μ
  retainedNestedDirichletTransform hG Ω V J C (F B f + B)

/-- The physical fixed-point and reconstructed-field comparisons of (iv). -/
def RetainedNestedDirichletSolutionsAt (hG : G.LieInput) (Ω Ω' : Set Torus) (V : Cfg)
    (J : Forms) (a₅ : ℝ) (C : Forms → Rows[Ω]) (C' : Forms → Rows[Ω'])
    (F F' : Forms → Forms → Forms) : Prop :=
  let P := piF1 hG (D[Ω])
  let n := landauFieldNorm V (fun _ => 1)
  let f₀ := retainedSecondProjectedGreen hG Ω' V J J
  let H₀ := dirichletH0 hG Ω V
  (∀ B f : Forms, P B = B → P f = f → n B ≤ a₅ → n f ≤ a₅ / 4 → F' B f = F B f) ∧
  (∀ (μ : LBond S → Mat) (f : Forms), RetainedDirichletLayerSupport Ω μ →
    P f = f → n (H₀ μ) ≤ a₅ → n f ≤ a₅ / 4 →
    retainedNestedDirichletSolution hG Ω' V J C' F' μ f =
      retainedNestedDirichletSolution hG Ω V J C F μ f) ∧
  ∀ μ : LBond S → Mat, RetainedDirichletLayerSupport Ω μ →
    n (H₀ μ) ≤ a₅ → n f₀ ≤ a₅ / 4 →
    retainedNestedDirichletSolution hG Ω' V J C' F' μ f₀ =
      retainedNestedDirichletSolution hG Ω V J C F μ
        (retainedSecondProjectedGreen hG Ω V J (retainedDirichletBondCut Ω J))

/-- The nested-domain lemma with the actual operators and the
single-domain fixed-point data taken from the triple proposition. -/
def RetainedNestedDirichletTheorem (hG : G.LieInput) : Prop :=
  ∀ (Ω Ω' : Set Torus), Ω ⊆ Ω' → S.IsWide Ω → S.IsWide Ω' →
    2 * S.L ≤ S.R * S.L^S.mM →
  ∀ (V : Cfg) (J : Forms),
    RetainedNestedDirichletPairData hG Ω V J → RetainedNestedDirichletPairData hG Ω' V J →
    RetainedNestedDirichletOperatorsAt hG Ω Ω' V J ∧
  ∀ (B θ c₄ κ κ' a₅ : ℝ) (C : Forms → Rows[Ω]) (C' : Forms → Rows[Ω']),
    let r₃ := retainedLinearisingRadius S.L c₄ κ κ' B
    0 < r₃ → 0 < a₅ → 2 * a₅ < r₃ →
    RetainedLinearisingPairAt Ω V (retainedLinearisingHpi hG Ω V J) B θ c₄ κ κ' C →
    RetainedLinearisingPairAt Ω' V (retainedLinearisingHpi hG Ω' V J) B θ c₄ κ κ' C' →
    RetainedNestedDirichletLinearisingAt hG Ω Ω' V J r₃ C C' ∧
    ∀ (F F' : Forms → Forms → Forms),
      RetainedNestedDirichletFixedPointData hG Ω V J a₅ C F →
      RetainedNestedDirichletFixedPointData hG Ω' V J a₅ C' F' →
      RetainedNestedDirichletSolutionsAt hG Ω Ω' V J a₅ C C' F F'

omit [NeZero N] in
/-- Restriction preserves both endpoint conditions of a layer bond. -/
theorem retained_nested_layer_subset {Ω Ω' : Set Torus} (h : Ω ⊆ Ω') :
    retainedLayerBonds S Ω ⊆ retainedLayerBonds S Ω' :=
  fun _ hc => ⟨h hc.1, h hc.2⟩

omit [NeZero N] in
theorem retained_nested_outside_scale_zero (Ω : Set Torus) (hWide : WideDom S (D[Ω]))
    (i : Fin 4) (x : Fine) (hx : x ∉ bondsOf (D[Ω]) i) :
    (i, x) ∉ RetainedVariational.supportInteriorBonds S := by
  intro hx₁
  apply hx
  have hc : 1 ≤ 5 * S.L := by have := S.Lpos; omega
  rcases hx₁ with h | h
  · have he := S.mem_toDomSeq_Ω.mp h
    exact ⟨hWide x x he (by rw [dinf_self'']; omega), hWide (x + unit _ i) x he
      ((dinf_add_unit x i).trans hc)⟩
  · have he := S.mem_toDomSeq_Ω.mp h
    refine ⟨hWide x (x + unit _ i) he ?_, hWide (x + unit _ i) (x + unit _ i) he
      (by rw [dinf_self'']; omega)⟩
    rw [Blocks.dinf_comm]
    exact (dinf_add_unit x i).trans hc

/-- An actual supported fine field lies in the smaller domain exactly
when its averages vanish on the additional layer bonds. -/
theorem retained_nested_form_support (hG : G.LieInput) {Ω Ω' : Set Torus} (hNested : Ω ⊆ Ω')
    (hWide : WideDom S (D[Ω])) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (V : Cfg) (A : Forms) (hA : piF1 hG (D[Ω']) A = A) :
    piF1 hG (D[Ω]) A = A ↔
      ∀ c ∈ retainedLayerBonds S Ω', c ∉ retainedLayerBonds S Ω →
        Qseq S (fun _ => True) logM V A c = 0 := by
  constructor
  · intro h c _ hc
    exact retained_landau_Qseq_zero_off_layer hG Ω hRM hWide V A h c hc
  · intro h
    funext i x
    have hLarge := congrFun (congrFun hA i) x
    change (bondsOf (D[Ω']) i).indicator (fun y => piProj hG (A i y)) x = A i x at hLarge
    change (bondsOf (D[Ω]) i).indicator (fun y => piProj hG (A i y)) x = A i x
    by_cases hSmall : x ∈ bondsOf (D[Ω]) i
    · have hBig : x ∈ bondsOf (D[Ω']) i := ⟨hNested hSmall.1, hNested hSmall.2⟩
      rw [Set.indicator_of_mem hBig] at hLarge
      rw [Set.indicator_of_mem hSmall]
      exact hLarge
    · rw [Set.indicator_of_notMem hSmall]
      by_cases hBig : x ∈ bondsOf (D[Ω']) i
      · let hExt := retained_nested_outside_scale_zero Ω hWide i x hSmall
        let c := RetainedVariational.supportZeroBond S i x hExt
        have hLargeRow : c ∈ retainedLayerBonds S Ω' := by
          change S.ef x ∈ Ω' ∧ S.bend 0 (S.ef x) i ∈ Ω'
          rw [← ef_add_unit]
          exact hBig
        have hSmallRow : c ∉ retainedLayerBonds S Ω := by
          change ¬ (S.ef x ∈ Ω ∧ S.bend 0 (S.ef x) i ∈ Ω)
          rw [← ef_add_unit]
          exact hSmall
        exact (h c hLargeRow hSmallRow).symm.trans
          (RetainedVariational.support_Qseq_exterior S V A i x hExt)
      · rwa [Set.indicator_of_notMem hBig] at hLarge

omit [NeZero N] in
/-- The exact average on the larger layer is the zero extension of
the retained average on a smaller supported field. -/
theorem retained_nested_average_support (hG : G.LieInput) (Ω : Set Torus)
    (hWide : WideDom S (D[Ω])) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (V : Cfg) (A : Forms) (hA : piF1 hG (D[Ω]) A = A) :
    extendLayerData S (retainedLinearisingAverage Ω V A) = Qseq S (fun _ => True) logM V A := by
  funext c
  by_cases hc : c ∈ retainedLayerBonds S Ω
  · simp only [extendLayerData, dite_eq_left hc, retainedLinearisingAverage, LinearMap.pi_apply,
      LinearMap.comp_apply, LinearMap.proj_apply]
  · rw [extendLayerData_zero S _ hc]
    exact (retained_landau_Qseq_zero_off_layer hG Ω hRM hWide V A hA c hc).symm

/-- Restrict ambient layer data and extend them by zero on the
unretained rows. -/
def retainedDirichletLayerCut (Ω : Set Torus) (ν : LBond S → Mat) : LBond S → Mat :=
  extendLayerData S (fun c : retainedLayerBonds S Ω => ν c.val)

/-- The compressed adjoint uses only the restriction of its input
to the retained rows. -/
theorem retained_nested_adjoint_average_cut (hG : G.LieInput) (Ω : Set Torus)
    (hWide : WideDom S (D[Ω])) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (V : Cfg) (ν : LBond S → Mat) :
    piF1 hG (D[Ω]) (QseqStar S (fun _ => True) logM V ν) =
      piF1 hG (D[Ω]) (QseqStar S (fun _ => True) logM V (retainedDirichletLayerCut Ω ν)) := by
  let P := piF1 hG (D[Ω])
  let Qs := QseqStar S (fun _ => True) logM V
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  change P (Qs ν) = P (Qs (retainedDirichletLayerCut Ω ν))
  apply sub_eq_zero.mp
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro A
  change B (P (Qs ν) - P (Qs (retainedDirichletLayerCut Ω ν))) A = 0
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  have hPair (μ : LBond S → Mat) : B (P (Qs μ)) A = pairLB S N μ (Qseq S (fun _ => True) logM V (P A)) :=
    (CriticalSequence.piF1_symm hG (D[Ω]) (aC S) (Qs μ) A).trans
      (QseqStar_spec S (fun _ => True) logM V μ (P A))
  have hQ := retained_nested_average_support hG Ω hWide hRM V (P A) (piF1_idem hG (D[Ω]) A)
  rw [hPair ν, hPair (retainedDirichletLayerCut Ω ν), ← hQ,
    pairLB_symm S N ν _, pairLB_symm S N (retainedDirichletLayerCut Ω ν) _]
  rw [extendLayerData_pair S, extendLayerData_pair S]
  apply Finset.sum_congr rfl
  intro c _
  simp only [retainedDirichletLayerCut, extendLayerData, dite_eq_left c.property]

omit [NeZero N] in
private theorem retained_nested_scalar_cut_supported (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hNested : Ω ⊆ Ω') (f : Scalars) (hf : ∀ x ∉ D[Ω], f x = 0) :
    piF0 hG (D[Ω]) f = piF0 hG (D[Ω']) f := by
  funext x
  change (D[Ω]).indicator (fun y => piProj hG (f y)) x =
    (D[Ω']).indicator (fun y => piProj hG (f y)) x
  by_cases hx : x ∈ D[Ω]
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ D[Ω'] from hNested hx)]
  · rw [Set.indicator_of_notMem hx]
    by_cases hx' : x ∈ D[Ω']
    · rw [Set.indicator_of_mem hx', hf x hx]
      exact (RelativeAverage.piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem).symm
    · rw [Set.indicator_of_notMem hx']

theorem retained_nested_wide_margin (Ω : Set Torus) (hWide : S.IsWide Ω) :
    ∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ Ω := by
  intro z hz x hx
  rcases hWide with he | hw
  · rw [he]
    exact Set.mem_univ _
  · exact hw x ⟨z, hz, hx.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Lattices.sp_pos S.Lpos _).le)⟩

private theorem retained_nested_scalar_kernel_compressions (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hNested : Ω ⊆ Ω') (hWide : S.IsWide Ω) (V : Cfg) (f : Scalars)
    (hf : Qpseq S (fun _ => True) logM V f = 0) :
    let A := DeltaP S (fun _ => True) logM V 1
    piF0 hG (D[Ω]) f = piF0 hG (D[Ω']) f ∧
    piF0 hG (D[Ω]) (A f) = piF0 hG (D[Ω']) (A f) := by
  intro A
  have hSupport (x : Fine) (hx : x ∉ D[Ω]) : f x = 0 ∧ A f x = 0 :=
    scalar_avg_kernel_delta_supported S (fun _ => True) logM V 1 Ω
      (retained_nested_wide_margin Ω hWide) f hf x hx
  exact ⟨retained_nested_scalar_cut_supported hG hNested f (fun x hx => (hSupport x hx).1),
    retained_nested_scalar_cut_supported hG hNested (A f) (fun x hx => (hSupport x hx).2)⟩

private theorem retained_nested_scalar_ranges (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hNested : Ω ⊆ Ω') (hWide : S.IsWide Ω) (V : Cfg) (J : Forms)
    (hPair : RetainedNestedDirichletPairData hG Ω V J) (hPair' : RetainedNestedDirichletPairData hG Ω' V J) :
    Set.range (RsD S hG (fun _ => True) logM V 1 (D[Ω])) =
      Set.range (RsD S hG (fun _ => True) logM V 1 (D[Ω'])) := by
  let P := piF0 hG (D[Ω])
  let P' := piF0 hG (D[Ω'])
  let Q := Qpseq S (fun _ => True) logM V
  let A := DeltaP S (fun _ => True) logM V 1
  have hR := scalar_dirichlet_projection_range S hG (data[Ω,V,J])
    hPair.base.1 hPair.base.2.1 hPair.scalarAverage
  have hR' := scalar_dirichlet_projection_range S hG (data[Ω',V,J])
    hPair'.base.1 hPair'.base.2.1 hPair'.scalarAverage
  change Set.range (RsD S hG (fun _ => True) logM V 1 (D[Ω])) =
    {w | ∃ f, P f = f ∧ Q f = 0 ∧ P (A f) = w} at hR
  change Set.range (RsD S hG (fun _ => True) logM V 1 (D[Ω'])) =
    {w | ∃ f, P' f = f ∧ Q f = 0 ∧ P' (A f) = w} at hR'
  rw [hR, hR']
  ext w
  constructor
  · rintro ⟨f, hf, hQ, hA⟩
    obtain ⟨hEq, hEq'⟩ := retained_nested_scalar_kernel_compressions hG hNested hWide V f hQ
    exact ⟨f, hEq.symm.trans hf, hQ, hEq'.symm.trans hA⟩
  · rintro ⟨f, hf, hQ, hA⟩
    obtain ⟨hEq, hEq'⟩ := retained_nested_scalar_kernel_compressions hG hNested hWide V f hQ
    exact ⟨f, hEq.trans hf, hQ, hEq'.trans hA⟩

/-- The scalar remainder is the same projection on both domains:
its range consists of the images of the common scalar-average kernel. -/
theorem retained_nested_scalar_remainder (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hNested : Ω ⊆ Ω') (hWide : S.IsWide Ω) (V : Cfg) (J : Forms)
    (hPair : RetainedNestedDirichletPairData hG Ω V J) (hPair' : RetainedNestedDirichletPairData hG Ω' V J) :
    RsD S hG (fun _ => True) logM V 1 (D[Ω]) = RsD S hG (fun _ => True) logM V 1 (D[Ω']) := by
  let R := RsD S hG (fun _ => True) logM V 1 (D[Ω])
  let R' := RsD S hG (fun _ => True) logM V 1 (D[Ω'])
  let B := pairForm0 (N := N) (n := SequenceAverages.N0 S) (aC S)
  have hRange : Set.range R = Set.range R' := retained_nested_scalar_ranges hG hNested hWide V J hPair hPair'
  have hId (f : Scalars) : R (R f) = R f :=
    dirichlet_Rs_idem S hG (data[Ω,V,J]) hPair.base.2.1 f
  have hId' (f : Scalars) : R' (R' f) = R' f :=
    dirichlet_Rs_idem S hG (data[Ω',V,J]) hPair'.base.2.1 f
  have hRfix (f : Scalars) : R (R' f) = R' f := by
    obtain ⟨z, hz⟩ : R' f ∈ Set.range R := hRange.symm ▸ ⟨f, rfl⟩
    rw [← hz, hId]
  have hR'fix (f : Scalars) : R' (R f) = R f := by
    obtain ⟨z, hz⟩ : R f ∈ Set.range R' := hRange ▸ ⟨f, rfl⟩
    rw [← hz, hId']
  have hSym (f g : Scalars) : B (R f) g = B f (R g) :=
    RsD_symm S hG (data[Ω,V,J]) hPair.base.1 hPair.base.2.1 f g
  have hSym' (f g : Scalars) : B (R' f) g = B f (R' g) :=
    RsD_symm S hG (data[Ω',V,J]) hPair'.base.1 hPair'.base.2.1 f g
  change R = R'
  apply LinearMap.ext
  intro f
  apply sub_eq_zero.mp
  apply (pairForm0_nondegenerate (a0_pos S)).1
  intro g
  change B (R f - R' f) g = 0
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  calc
    B (R f) g = B f (R g) := hSym _ _
    _ = B f (R' (R g)) := by rw [hR'fix]
    _ = B (R' f) (R g) := (hSym' _ _).symm
    _ = B (R (R' f)) g := (hSym _ _).symm
    _ = B (R' f) g := by rw [hRfix]

/-- Applying the scalar Green to the common remainder gives the
same scalar potential of the gauge function on both domains. -/
theorem retained_nested_scalar_gauge_response (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hNested : Ω ⊆ Ω') (hWide : S.IsWide Ω) (V : Cfg) (J : Forms)
    (hPair : RetainedNestedDirichletPairData hG Ω V J) (hPair' : RetainedNestedDirichletPairData hG Ω' V J) :
    Gp S hG (fun _ => True) logM V 1 (D[Ω]) ∘ₗ RsD S hG (fun _ => True) logM V 1 (D[Ω]) =
      Gp S hG (fun _ => True) logM V 1 (D[Ω']) ∘ₗ RsD S hG (fun _ => True) logM V 1 (D[Ω']) := by
  let P (A : Set Torus) := piF0 hG (D[A])
  let A := DeltaP S (fun _ => True) logM V 1
  let F (Ω : Set Torus) := Gp S hG (fun _ => True) logM V 1 (D[Ω])
  let R (Ω : Set Torus) := RsD S hG (fun _ => True) logM V 1 (D[Ω])
  have hRe : R Ω = R Ω' := retained_nested_scalar_remainder hG hNested hWide V J hPair hPair'
  have hRange := scalar_dirichlet_projection_range S hG (data[Ω,V,J])
    hPair.base.1 hPair.base.2.1 hPair.scalarAverage
  change Set.range (R Ω) = {w | ∃ f, P Ω f = f ∧ Qpseq S (fun _ => True) logM V f = 0 ∧
    P Ω (A f) = w} at hRange
  have hInverse (Ω₀ : Set Torus) (hUnit : IsUnit (ckern (P Ω₀) A))
      (g : Scalars) (hg : P Ω₀ g = g) : F Ω₀ (P Ω₀ (A g)) = g := by
    have hId := piF0_idem hG (D[Ω₀])
    have h : F Ω₀ (A (P Ω₀ g)) = P Ω₀ g := cinv_T_P hId hUnit g
    have hAbs := cinv_P (T := A) hId (A g)
    change F Ω₀ (P Ω₀ (A g)) = F Ω₀ (A g) at hAbs
    rw [hg] at h
    exact hAbs.trans h
  apply LinearMap.ext
  intro f
  have hf : R Ω f ∈ Set.range (R Ω) := ⟨f, rfl⟩
  rw [hRange] at hf
  obtain ⟨g, hg, hQg, hAg⟩ := hf
  obtain ⟨hEq, hEq'⟩ := retained_nested_scalar_kernel_compressions hG hNested hWide V g hQg
  have hf' : P Ω' (A g) = R Ω' f := hEq'.symm.trans (hAg.trans (LinearMap.congr_fun hRe f))
  change F Ω (R Ω f) = F Ω' (R Ω' f)
  rw [← hAg, ← hf', hInverse Ω hPair.base.1 g hg, hInverse Ω' hPair'.base.1 g (hEq.symm.trans hg)]

/-- The common scalar remainder and gauge potential make both
uncorrected and first-order vector precisions agree before compression. -/
theorem retained_nested_first_precisions (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hNested : Ω ⊆ Ω') (hWide : S.IsWide Ω) (V : Cfg) (J : Forms)
    (hPair : RetainedNestedDirichletPairData hG Ω V J) (hPair' : RetainedNestedDirichletPairData hG Ω' V J) :
    T[hG,Ω,V] = T[hG,Ω',V] ∧
    dirichletDeltaPi S hG (data[Ω,V,J]) = dirichletDeltaPi S hG (data[Ω',V,J]) := by
  have hR := retained_nested_scalar_remainder hG hNested hWide V J hPair hPair'
  have hScalar := retained_nested_scalar_gauge_response hG hNested hWide V J hPair hPair'
  have hGauge : dirichletGaugeFunction S hG (data[Ω,V,J]) = dirichletGaugeFunction S hG (data[Ω',V,J]) := by
    change (Gp S hG (fun _ => True) logM V 1 (D[Ω]) ∘ₗ
      RsD S hG (fun _ => True) logM V 1 (D[Ω])) ∘ₗ Ds1L (aC S) V =
      (Gp S hG (fun _ => True) logM V 1 (D[Ω']) ∘ₗ
        RsD S hG (fun _ => True) logM V 1 (D[Ω'])) ∘ₗ Ds1L (aC S) V
    rw [hScalar]
  constructor
  · unfold DeltaAD
    rw [hR]
  · unfold dirichletDeltaPi
    rw [hGauge]
    rfl

omit [NeZero N] in
private theorem retained_nested_layer_cut_exterior (Ω : Set Torus) (μ : LBond S → Mat) :
    RetainedDirichletLayerSupport Ω (retainedDirichletLayerCut Ω μ) :=
  fun c hc => extendLayerData_zero S _ hc

private theorem retained_nested_layer_inverse_extend (hG : G.LieInput) (Ω : Set Torus) (V : Cfg)
    (F : Module.End ℂ Forms) (ν : Rows[Ω]) :
    retainedLayerInverseL hG Ω V F (extendLayerData S ν) =
      extendLayerData S (retainedLayerGreenSolve hG V F ν) := by
  funext c
  rw [retainedLayerInverseL_apply]
  have h : (fun r : retainedLayerBonds S Ω => extendLayerData S ν r.val) = ν := by
    funext r
    simp only [extendLayerData, dite_eq_left r.property]
  rw [h]

private theorem retained_nested_layer_block_injective (hG : G.LieInput) (Ω : Set Torus) (V : Cfg)
    (F : Module.End ℂ Forms)
    (hY : IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG (ΩD := Ω) V F)))
    (hF : ∀ A : Forms, piF1 hG (D[Ω]) (F A) = F A)
    (hQ : ∀ A : Forms, piF1 hG (D[Ω]) A = A →
      ∀ c : retainedLayerBonds S Ω, Qseq S (fun _ => True) logM V A c.val ∈ G.lieC)
    (ν : Rows[Ω]) (hν : ∀ c, ν c ∈ G.lieC)
    (hK : ∀ c : retainedLayerBonds S Ω, Qseq S (fun _ => True) logM V
      (F (QseqStar S (fun _ => True) logM V (extendLayerData S ν))) c.val = 0) : ν = 0 := by
  let E : Submodule ℂ Rows[Ω] := Submodule.pi Set.univ (fun _ => GaugeGroup.lieCSubmodule hG)
  let Qs := QseqStar S (fun _ => True) logM V
  let Y := retainedLinearisingAverage Ω V ∘ₗ F ∘ₗ Qs ∘ₗ retainedLayerExtendL Ω
  have hPres (ν : Rows[Ω]) : Y ν ∈ E := by
    apply Submodule.mem_pi.mpr
    intro c _
    exact (GaugeGroup.mem_lieCSubmodule hG).mpr (hQ _ (hF _) c)
  let L : Module.End ℂ E := (Y ∘ₗ E.subtype).codRestrict E (fun v => hPres v.val)
  have hL (w : E) (c : retainedLayerBonds S Ω) :
      (L w).val c = Qseq S (fun _ => True) logM V (F (Qs (extendLayerData S w.val))) c.val := by
    change Qseq S (fun _ => True) logM V (F (Qs (retainedLayerExtendL Ω w.val))) c.val = _
    rw [retainedLayerExtendL_eq]
  have hSurj : Function.Surjective L := by
    intro w
    let μ := retainedLayerGreenSolve hG V F w.val
    have hμ : μ ∈ E := Submodule.mem_pi.mpr fun c _ =>
      (GaugeGroup.mem_lieCSubmodule hG).mpr (retainedLayerUnscale_mem hG _ c)
    refine ⟨⟨μ, hμ⟩, Subtype.ext (funext fun c => ?_)⟩
    rw [hL]
    have hLie (c : retainedLayerBonds S Ω) : w.val c ∈ G.lieC :=
      (GaugeGroup.mem_lieCSubmodule hG).mp (Submodule.mem_pi.mp w.property c (Set.mem_univ _))
    have h := retained_landau_layer_rightInverse hG Ω V F hY hF hQ w.val hLie c
    rw [retained_nested_layer_inverse_extend hG Ω V F w.val] at h
    exact h
  let ν₀ : E := ⟨ν, Submodule.mem_pi.mpr fun c _ => (GaugeGroup.mem_lieCSubmodule hG).mpr (hν c)⟩
  have hZero : L ν₀ = L 0 := by
    rw [map_zero]
    apply Subtype.ext
    funext c
    rw [hL]
    exact hK c
  have hInjective : Function.Injective L := LinearMap.injective_iff_surjective.mpr hSurj
  exact congrArg Subtype.val (hInjective hZero)

/-- The ambient formula for the constrained affine response
specialises to the retained lift and projected Green operator. -/
def retainedNestedConstrainedResponse (hG : G.LieInput) (Ω : Set Torus) (V : Cfg)
    (T : Module.End ℂ Forms) (μ : LBond S → Mat) (f : Forms) : Forms :=
  let F := cinv (piF1 hG (D[Ω])) T
  let ν := μ - Qseq S (fun _ => True) logM V (F f)
  F f + F (QseqStar S (fun _ => True) logM V (retainedLayerInverseL hG Ω V F ν))

theorem retained_nested_response_equations (hG : G.LieInput) (Ω : Set Torus) (V : Cfg)
    (T : Module.End ℂ Forms) (μ : LBond S → Mat) (f : Forms) :
    let P := piF1 hG (D[Ω])
    let F := cinv P T
    let Q := Qseq S (fun _ => True) logM V
    let Qs := QseqStar S (fun _ => True) logM V
    let A := retainedNestedConstrainedResponse hG Ω V T μ f
    IsUnit (ckern P T) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG (ΩD := Ω) V F)) →
    (∀ u : Forms, P u = u → ∀ c : retainedLayerBonds S Ω, Q u c.val ∈ G.lieC) →
    P A = A ∧ (∀ c : retainedLayerBonds S Ω, Q A c.val = piProj hG (μ c.val)) ∧
    ∃ ν : Rows[Ω], (∀ c, ν c ∈ G.lieC) ∧
      P (T A) = P f + P (Qs (extendLayerData S ν)) := by
  intro P F Q Qs A hUnit hY hQ
  let η : Rows[Ω] := fun c => μ c.val - Q (F f) c.val
  let ν : Rows[Ω] := retainedLayerGreenSolve hG V F η
  have he : retainedLayerInverseL hG Ω V F (μ - Q (F f)) = extendLayerData S ν := by
    funext c
    exact retainedLayerInverseL_apply hG Ω V F _ c
  have hA : A = F f + F (Qs (extendLayerData S ν)) := by
    unfold A retainedNestedConstrainedResponse
    dsimp only
    change F f + F (Qs (retainedLayerInverseL hG Ω V F (μ - Q (F f)))) =
      F f + F (Qs (extendLayerData S ν))
    rw [he]
  have hF (g : Forms) : P (F g) = F g := P_cinv (piF1_idem hG (D[Ω])) g
  have hFT (g : Forms) : P (T (F g)) = P g := P_T_cinv (piF1_idem hG (D[Ω])) hUnit g
  refine ⟨?_, ?_, ν, fun c => retainedLayerUnscale_mem hG _ c, ?_⟩
  · rw [hA, map_add, hF, hF]
  · intro c
    have h₁ : piProj hG (Q (F f) c.val) = Q (F f) c.val :=
      RelativeAverage.piProj_self hG (hQ _ (hF _) c)
    have hz := retainedLayerGreenSolve_projected hG V F η hY c
    change piProj hG (Q (F (Qs (extendLayerData S ν))) c.val) = piProj hG (η c) at hz
    rw [RelativeAverage.piProj_self hG (hQ _ (hF _) c)] at hz
    rw [hA, map_add, Pi.add_apply, hz]
    let L : Mat →ₗ[ℂ] Mat := ⟨⟨piProj hG, proj_add hG⟩, proj_smul hG⟩
    change Q (F f) c.val + L (μ c.val - Q (F f) c.val) = L (μ c.val)
    rw [map_sub, show L (Q (F f) c.val) = Q (F f) c.val from h₁]
    abel
  · rw [hA, map_add, map_add, hFT, hFT]

theorem retained_nested_constrained_unique (hG : G.LieInput) (Ω : Set Torus) (V : Cfg)
    (T : Module.End ℂ Forms) (f A B : Forms) :
    let P := piF1 hG (D[Ω])
    let F := cinv P T
    let Q := Qseq S (fun _ => True) logM V
    let Qs := QseqStar S (fun _ => True) logM V
    IsUnit (ckern P T) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG (ΩD := Ω) V F)) →
    (∀ u : Forms, P u = u → ∀ c : retainedLayerBonds S Ω, Q u c.val ∈ G.lieC) →
    P A = A → P B = B → (∀ c : retainedLayerBonds S Ω, Q A c.val = Q B c.val) →
    (∃ ν : Rows[Ω], (∀ c, ν c ∈ G.lieC) ∧ P (T A) = P f + P (Qs (extendLayerData S ν))) →
    (∃ ν : Rows[Ω], (∀ c, ν c ∈ G.lieC) ∧ P (T B) = P f + P (Qs (extendLayerData S ν))) →
    A = B := by
  intro P F Q Qs hT hY hQ hA hB hSame
  rintro ⟨ν, hν, hEq⟩ ⟨ν', hν', hEq'⟩
  let w := A - B
  let μ := ν - ν'
  have hw : P w = w := by dsimp only [w]; rw [map_sub, hA, hB]
  have hμ (c : retainedLayerBonds S Ω) : μ c ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).sub_mem (hν c) (hν' c)
  have hRight : P (T w) = P (Qs (extendLayerData S μ)) := by
    dsimp only [w, μ]
    rw [map_sub, map_sub, hEq, hEq']
    have hExt : extendLayerData S (ν - ν') = extendLayerData S ν - extendLayerData S ν' := by
      rw [← retainedLayerExtendL_eq, map_sub, retainedLayerExtendL_eq, retainedLayerExtendL_eq]
    rw [hExt, map_sub, map_sub]
    abel
  have hId := piF1_idem hG (D[Ω])
  have hInv : F (T (P w)) = P w := cinv_T_P hId hT w
  have hAbs (g : Forms) : F (P g) = F g := cinv_P hId g
  have he : w = F (Qs (extendLayerData S μ)) := by
    rw [hw] at hInv
    calc
      w = F (T w) := hInv.symm
      _ = F (P (T w)) := (hAbs _).symm
      _ = F (P (Qs (extendLayerData S μ))) := congrArg F hRight
      _ = _ := hAbs _
  have hZero (c : retainedLayerBonds S Ω) : Q (F (Qs (extendLayerData S μ))) c.val = 0 := by
    rw [← he]
    dsimp only [w]
    rw [map_sub, Pi.sub_apply, hSame c, sub_self]
  have hF (g : Forms) : P (F g) = F g := P_cinv hId g
  have hμ₀ := retained_nested_layer_block_injective hG Ω V F hY hF hQ μ hμ hZero
  have hw₀ : w = 0 := by
    rw [he, hμ₀, ← retainedLayerExtendL_eq, map_zero, map_zero, map_zero]
  exact sub_eq_zero.mp hw₀

omit [NeZero N] in
private theorem retained_nested_compress_bond_cut (hG : G.LieInput) (Ω : Set Torus) (f : Forms) :
    piF1 hG (D[Ω]) (retainedDirichletBondCut Ω f) = piF1 hG (D[Ω]) f := by
  funext i x
  change (bondsOf (D[Ω]) i).indicator
      (fun y => piProj hG ((bondsOf (D[Ω]) i).indicator (f i) y)) x =
    (bondsOf (D[Ω]) i).indicator (fun y => piProj hG (f i y)) x
  by_cases hx : x ∈ bondsOf (D[Ω]) i
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

set_option maxRecDepth 4096 in
/-- Constrained responses for the two domains agree once their
precisions agree on the smaller supported space. -/
private theorem retained_nested_constrained_response_eq (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hNested : Ω ⊆ Ω') (hWide : WideDom S (D[Ω])) (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (V : Cfg) (T T' : Module.End ℂ Forms) (μ : LBond S → Mat) (f : Forms)
    (hμ : RetainedDirichletLayerSupport Ω μ) :
    let P := piF1 hG (D[Ω])
    let P' := piF1 hG (D[Ω'])
    let Q := Qseq S (fun _ => True) logM V
    let Qs := QseqStar S (fun _ => True) logM V
    IsUnit (ckern P T) → IsUnit (ckern P' T') →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG (ΩD := Ω) V (cinv P T))) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω') (V := lieCE hG)
      (retainedLayerGreenKernel hG (ΩD := Ω') V (cinv P' T'))) →
    (∀ u : Forms, P u = u → ∀ c : retainedLayerBonds S Ω, Q u c.val ∈ G.lieC) →
    (∀ u : Forms, P' u = u → ∀ c : retainedLayerBonds S Ω', Q u c.val ∈ G.lieC) →
    (∀ u : Forms, P u = u → P (T' u) = P (T u)) →
    retainedNestedConstrainedResponse hG Ω' V T' μ f =
      retainedNestedConstrainedResponse hG Ω V T μ (retainedDirichletBondCut Ω f) := by
  intro P P' Q Qs hT hT' hY hY' hQ hQ' hPrec
  let f₀ := retainedDirichletBondCut Ω f
  let A := retainedNestedConstrainedResponse hG Ω V T μ f₀
  let A' := retainedNestedConstrainedResponse hG Ω' V T' μ f
  obtain ⟨hA, hQA, hEq⟩ := retained_nested_response_equations hG Ω V T μ f₀ hT hY hQ
  obtain ⟨hA', hQA', ν', hν', hEq'⟩ := retained_nested_response_equations hG Ω' V T' μ f hT' hY' hQ'
  have hSmall : P A' = A' := by
    apply (retained_nested_form_support hG hNested hWide hRM V A' hA').2
    intro c hc hc'
    have he := hQA' ⟨c, hc⟩
    rw [hμ c hc'] at he
    exact he.trans (RelativeAverage.piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem)
  have hRestr (g : Forms) : P (P' g) = P g := by
    have hDom : D[Ω] ⊆ D[Ω'] := fun _ hx => hNested hx
    exact LinearMap.congr_fun (piF1_nested hG hDom).2 g
  have hPId (g : Forms) : P (P g) = P g := piF1_idem hG (D[Ω]) g
  let ν : Rows[Ω] := fun c => extendLayerData S ν' c.val
  have hν (c : retainedLayerBonds S Ω) : ν c ∈ G.lieC := by
    have hc := retained_nested_layer_subset hNested c.property
    simpa only [ν, extendLayerData, dite_eq_left hc] using hν' ⟨c.val, hc⟩
  have hEqSmall : P (T A') = P f₀ + P (Qs (extendLayerData S ν)) := by
    have h := congrArg P hEq'
    change P (P' (T' A')) = P (P' f + P' (Qs (extendLayerData S ν'))) at h
    rw [hRestr, map_add, hRestr, hRestr, hPrec A' hSmall] at h
    rw [retained_nested_compress_bond_cut hG Ω f]
    exact h.trans (congrArg (fun g : Forms => P f + g)
      (retained_nested_adjoint_average_cut hG Ω hWide (by exact_mod_cast hRM) V (extendLayerData S ν')))
  have hQAeq (c : retainedLayerBonds S Ω) : Q A' c.val = Q A c.val :=
    (hQA' ⟨c.val, retained_nested_layer_subset hNested c.property⟩).trans (hQA c).symm
  exact retained_nested_constrained_unique hG Ω V T f₀ A' A hT hY hQ hSmall hA hQAeq
    ⟨ν, hν, hEqSmall⟩ hEq

omit [NeZero N] in
private theorem retained_dirichlet_bond_cut_zero (Ω : Set Torus) :
    retainedDirichletBondCut (N := N) Ω 0 = 0 := by
  funext i x
  simp [retainedDirichletBondCut]

/-- The two prescribed-average lifts agree on the extended data of
the smaller domain. -/
theorem retained_nested_minimiser_lifts (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hNested : Ω ⊆ Ω') (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (V : Cfg) (J : Forms)
    (hPair : RetainedNestedDirichletPairData hG Ω V J) (hPair' : RetainedNestedDirichletPairData hG Ω' V J)
    (μ : LBond S → Mat) (hμ : RetainedDirichletLayerSupport Ω μ) :
    dirichletHpi hG Ω' V J μ = dirichletHpi hG Ω V J μ ∧
    dirichletH0 hG Ω' V μ = dirichletH0 hG Ω V μ := by
  have hFine := (retained_landau_wide_domain_conditions Ω hWide).1
  obtain ⟨hT, hπ⟩ := retained_nested_first_precisions hG hNested hWide V J hPair hPair'
  have hZero := retained_dirichlet_bond_cut_zero (N := N) Ω
  have h₀ := retained_nested_constrained_response_eq hG hNested hFine hRM V T[hG,Ω,V] T[hG,Ω',V]
    μ 0 hμ hPair.base.2.2 hPair'.base.2.2 hPair.baseLayer hPair'.baseLayer
    hPair.vectorAverage hPair'.vectorAverage (fun u _ => by rw [hT])
  have h₁ := retained_nested_constrained_response_eq hG hNested hFine hRM V
    (T[hG,Ω,V] - dirichletDeltaPi S hG (data[Ω,V,J]))
    (T[hG,Ω',V] - dirichletDeltaPi S hG (data[Ω',V,J]))
    μ 0 hμ hPair.first hPair'.first hPair.firstLayer hPair'.firstLayer
    hPair.vectorAverage hPair'.vectorAverage (fun u _ => by rw [hT, hπ])
  rw [hZero] at h₀ h₁
  constructor
  · simpa only [retainedNestedConstrainedResponse, map_zero, sub_zero, zero_add, dirichletHpi,
      dirichletGpi, LinearMap.comp_apply] using h₁
  · simpa only [retainedNestedConstrainedResponse, map_zero, sub_zero, zero_add, dirichletH0,
      GsD, LinearMap.comp_apply] using h₀

omit [NeZero N] in
theorem retained_nested_quadratic_zero_scale (V : Cfg) (A B : Forms) (c : LBond S)
    (hc : c.scale = 0) : C2 S (fun _ => True) logM V A B c = 0 := by
  let L : Forms →L[ℂ] Mat :=
    (aC S • (LinearMap.proj (crd S 0 c.val.2.1) ∘ₗ LinearMap.proj c.val.2.2 : Forms →ₗ[ℂ] Mat)).toContinuousLinearMap
  have h : remMap S (fun _ => True) logM V c = L := by
    funext A₀
    have h₀ : c.val.1 = 0 := hc
    change Bseq (hS S) S.mT S.k (fun _ => True) logM V (aC S • A₀)
        c.val.1 c.val.2.2 (crd S c.val.1 c.val.2.1) = L A₀
    rw [h₀]
    rfl
  have hDeriv : fderiv ℂ (remMap S (fun _ => True) logM V c) = fun _ => L := by
    funext A₀
    rw [h]
    exact L.fderiv
  change (((2 * c.ac : ℝ) : ℂ))⁻¹ • (fderiv ℂ (fderiv ℂ (remMap S (fun _ => True) logM V c)) 0 A B) = 0
  rw [hDeriv, fderiv_const_apply]
  simp only [ContinuousLinearMap.zero_apply, smul_zero]

omit [NeZero N] in
theorem retained_nested_quadratic_layer_support (Ω : Set Torus) (hWide : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (V : Cfg) (A B : Forms) :
    RetainedDirichletLayerSupport Ω (C2 S (fun _ => True) logM V A B) := by
  intro c hc
  have h₀ : c.scale = 0 := Nat.eq_zero_of_not_pos fun h =>
    hc (retained_of_scale_pos S Ω hRM (retained_nested_wide_margin Ω hWide) c h)
  exact retained_nested_quadratic_zero_scale V A B c h₀

/-- The second correction is the common symmetric form of the
quadratic averages paired with the two equal lifts. -/
theorem retained_nested_second_precision (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (V : Cfg) (J : Forms)
    (hH : ∀ μ : LBond S → Mat, RetainedDirichletLayerSupport Ω μ →
      dirichletHpi hG Ω' V J μ = dirichletHpi hG Ω V J μ) :
    dirichletDelta2 hG Ω V J = dirichletDelta2 hG Ω' V J := by
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let H (Ω₀ : Set Torus) := dirichletHpi hG Ω₀ V J
  let C := C2 S (fun _ => True) logM V
  let K (Ω₀ : Set Torus) : LinearMap.BilinForm ℂ Forms := C.compr₂
    ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG Ω₀ V J))
  have hK : K Ω = K Ω' := by
    apply LinearMap.ext
    intro A
    apply LinearMap.ext
    intro A'
    let ν := C A A'
    have hν := retained_nested_quadratic_layer_support Ω hWide hRM V A A'
    have hT (Ω₀ : Set Torus) : pairLB S N (dirichletHpiTransposeCurrent hG Ω₀ V J) ν = B J (H Ω₀ ν) :=
      transpose_spec _ _ _ _ _ _
    change (2 : ℂ) * pairLB S N (dirichletHpiTransposeCurrent hG Ω V J) ν =
      (2 : ℂ) * pairLB S N (dirichletHpiTransposeCurrent hG Ω' V J) ν
    rw [hT Ω, hT Ω', show H Ω' ν = H Ω ν from hH ν hν]
  exact congrArg (symOp B (pairForm1_nondegenerate (a0_pos S))) hK

private theorem retained_nested_pair_cut (hG : G.LieInput) (Ω : Set Torus) (f A : Forms)
    (hA : piF1 hG (D[Ω]) A = A) :
    pairForm1 (aC S) f A = pairForm1 (aC S) (retainedDirichletBondCut Ω f) A := by
  let P := piF1 hG (D[Ω])
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  calc
    B f A = B f (P A) := (congrArg (B f) hA).symm
    _ = B (P f) A := (CriticalSequence.piF1_symm hG (D[Ω]) _ f A).symm
    _ = B (P (retainedDirichletBondCut Ω f)) A := by rw [retained_nested_compress_bond_cut hG Ω f]
    _ = B (retainedDirichletBondCut Ω f) (P A) :=
      CriticalSequence.piF1_symm hG (D[Ω]) _ _ _
    _ = _ := congrArg (B _) hA

private theorem retained_nested_lift_transpose (hG : G.LieInput) (Ω : Set Torus)
    (H H' : (LBond S → Mat) →ₗ[ℂ] Forms)
    (hH : ∀ μ, RetainedDirichletLayerSupport Ω μ → H' μ = H μ)
    (hP : ∀ μ, piF1 hG (D[Ω]) (H μ) = H μ) (f : Forms) :
    ∀ c ∈ retainedLayerBonds S Ω,
      retainedNestedLayerTranspose H' f c = retainedNestedLayerTranspose H (retainedDirichletBondCut Ω f) c := by
  let η : Rows[Ω] := fun c => retainedNestedLayerTranspose H (retainedDirichletBondCut Ω f) c.val
  let η' : Rows[Ω] := fun c => retainedNestedLayerTranspose H' f c.val
  let B := wpair (N := N) (fun c : retainedLayerBonds S Ω => ((c.val.ac ^ 4 : ℝ) : ℂ))
  have hB : B.Nondegenerate :=
    wpair_nondegenerate _ (fun c => pow_pos c.val.ac_pos _)
  have hPair (ν : Rows[Ω]) : B ν η' = B ν η := by
    let μ := extendLayerData S ν
    have hμ : RetainedDirichletLayerSupport Ω μ := fun c hc => extendLayerData_zero S _ hc
    have ht (Y : (LBond S → Mat) →ₗ[ℂ] Forms) (g : Forms) :
        pairLB S N μ (retainedNestedLayerTranspose Y g) = pairForm1 (aC S) g (Y μ) :=
      (pairLB_symm S N _ _).trans (transpose_spec _ _ _ _ _ _)
    have hB₁ : B ν η' = pairLB S N μ (retainedNestedLayerTranspose H' f) := by
      rw [extendLayerData_pair S]
      rfl
    have hB₂ : B ν η = pairLB S N μ (retainedNestedLayerTranspose H (retainedDirichletBondCut Ω f)) := by
      rw [extendLayerData_pair S]
      rfl
    calc
      _ = pairForm1 (aC S) f (H' μ) := hB₁.trans (ht H' f)
      _ = pairForm1 (aC S) f (H μ) := congrArg (pairForm1 (aC S) f) (hH μ hμ)
      _ = pairForm1 (aC S) (retainedDirichletBondCut Ω f) (H μ) :=
        retained_nested_pair_cut hG Ω f (H μ) (hP μ)
      _ = _ := (hB₂.trans (ht H (retainedDirichletBondCut Ω f))).symm
  have hη : η' = η := by
    apply sub_eq_zero.mp
    apply hB.2
    intro ν
    rw [map_sub, hPair, sub_self]
  intro c hc
  exact congrFun hη ⟨c, hc⟩

set_option maxRecDepth 4096 in
/-- Clauses (i) and (ii) at the actual nested physical pair. -/
theorem retained_nested_dirichlet_operators (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hNested : Ω ⊆ Ω') (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (V : Cfg) (J : Forms)
    (hPair : RetainedNestedDirichletPairData hG Ω V J) (hPair' : RetainedNestedDirichletPairData hG Ω' V J) :
    RetainedNestedDirichletOperatorsAt hG Ω Ω' V J := by
  unfold RetainedNestedDirichletOperatorsAt
  dsimp only
  have hFine := (retained_landau_wide_domain_conditions Ω hWide).1
  have hLifts := retained_nested_minimiser_lifts hG hNested hWide hRM V J hPair hPair'
  have hH (μ : LBond S → Mat) : piF1 hG (D[Ω]) (dirichletHpi hG Ω V J μ) = dirichletHpi hG Ω V J μ :=
    P_cinv (piF1_idem hG (D[Ω])) _
  have hH₀ (μ : LBond S → Mat) : piF1 hG (D[Ω]) (dirichletH0 hG Ω V μ) = dirichletH0 hG Ω V μ :=
    P_cinv (piF1_idem hG (D[Ω])) _
  obtain ⟨hT, hπ⟩ := retained_nested_first_precisions hG hNested hWide V J hPair hPair'
  have h₂ := retained_nested_second_precision hG (Ω' := Ω') hWide hRM V J
    (fun μ hμ => (hLifts μ hμ).1)
  have hPrec : dirichletGcOperator hG Ω V J = dirichletGcOperator hG Ω' V J := by
    unfold dirichletGcOperator
    rw [hT, h₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨hh, hh₀⟩ := hLifts μ hμ
    exact ⟨hh, hh₀, hH μ, hH₀ μ⟩
  · intro f c hc
    exact ⟨retained_nested_lift_transpose hG Ω (dirichletH0 hG Ω V) (dirichletH0 hG Ω' V)
        (fun μ hμ => (hLifts μ hμ).2) hH₀ f c hc,
      retained_nested_lift_transpose hG Ω (dirichletHpi hG Ω V J) (dirichletHpi hG Ω' V J)
        (fun μ hμ => (hLifts μ hμ).1) hH f c hc⟩
  · intro f
    have h := retained_nested_constrained_response_eq hG hNested hFine hRM V
      (dirichletGcOperator hG Ω V J) (dirichletGcOperator hG Ω' V J) 0 f
      (fun c _ => rfl) hPair.second hPair'.second hPair.secondLayer hPair'.secondLayer
      hPair.vectorAverage hPair'.vectorAverage (fun u _ => by rw [hPrec])
    simpa only [retainedNestedConstrainedResponse, retainedSecondProjectedGreen, dirichletGc,
      zero_sub, map_neg, sub_eq_add_neg, zero_add,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply] using h
  · intro A₁ A₂ _ _
    rw [hT, hπ, h₂]
    exact ⟨rfl, rfl, rfl⟩

omit [NeZero N] in
private theorem retained_nested_layer_extend_restrict {Ω Ω' : Set Torus}
    (hNested : Ω ⊆ Ω') (ν : Rows[Ω'])
    (hν : RetainedDirichletLayerSupport Ω (extendLayerData S ν)) :
    extendLayerData S (fun c : retainedLayerBonds S Ω =>
      ν ⟨c.val, retained_nested_layer_subset hNested c.property⟩) = extendLayerData S ν := by
  funext c
  by_cases hc : c ∈ retainedLayerBonds S Ω
  · have hc' := retained_nested_layer_subset hNested hc
    simp only [extendLayerData, dite_eq_left hc, dite_eq_left hc']
  · rw [extendLayerData_zero S _ hc, hν c hc]

omit [NeZero N] in
private theorem retained_nested_quadratic_extension (Ω : Set Torus) (hWide : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (V : Cfg) (A B : Forms) :
    extendLayerData S (retainedConstraintQuadratic Ω V A B) = C2 S (fun _ => True) logM V A B := by
  funext c
  by_cases hc : c ∈ retainedLayerBonds S Ω
  · simp only [extendLayerData, dite_eq_left hc, retainedConstraintQuadratic]
  · rw [extendLayerData_zero S _ hc]
    exact (retained_nested_quadratic_layer_support Ω hWide hRM V A B c hc).symm

private theorem retained_nested_linearising_data (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hNested : Ω ⊆ Ω') (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (V : Cfg) (J : Forms) {B θ c₄ κ κ' : ℝ}
    (C : Forms → Rows[Ω]) (C' : Forms → Rows[Ω'])
    (hLift : ∀ μ : LBond S → Mat, RetainedDirichletLayerSupport Ω μ →
      dirichletHpi hG Ω' V J μ = dirichletHpi hG Ω V J μ)
    (hC : RetainedLinearisingPairAt Ω V (retainedLinearisingHpi hG Ω V J) B θ c₄ κ κ' C)
    (hC' : RetainedLinearisingPairAt Ω' V (retainedLinearisingHpi hG Ω' V J) B θ c₄ κ κ' C') :
    let r₃ := retainedLinearisingRadius S.L c₄ κ κ' B
    0 ≤ r₃ →
    ∀ A : Forms, landauValueNorm (fun _ => 1) (-1) A ≤ r₃ →
      extendLayerData S (C' A) = extendLayerData S (C A) ∧
      RetainedDirichletLayerSupport Ω (extendLayerData S (C' A)) := by
  intro r₃ hr₃ A hA
  let ν' := C' A
  let ν : Rows[Ω] := fun c => ν' ⟨c.val, retained_nested_layer_subset hNested c.property⟩
  have hν' : RetainedDirichletLayerSupport Ω (extendLayerData S ν') := by
    intro c hc
    by_cases hc' : c ∈ retainedLayerBonds S Ω'
    · have hj : c.scale = 0 := Nat.eq_zero_of_not_pos fun h =>
        hc (retained_of_scale_pos S Ω hRM (retained_nested_wide_margin Ω hWide) c h)
      simp only [extendLayerData, dite_eq_left hc']
      exact hC'.zero_layer A hA ⟨c, hc'⟩ hj
    · exact extendLayerData_zero S _ hc'
  have hExt : extendLayerData S ν = extendLayerData S ν' :=
    retained_nested_layer_extend_restrict hNested ν' hν'
  obtain ⟨hNorm', hFix'⟩ := hC'.solves A hA
  have hNorm : retainedLinearisingLayerNorm Ω (fun _ => 1) ν ≤ r₃ := by
    apply (retainedLinearisingLayerNorm_le Ω _ ν hr₃).2
    intro c
    exact (retainedLinearisingLayerNorm_le Ω' _ ν' hr₃).1 hNorm'
      ⟨c.val, retained_nested_layer_subset hNested c.property⟩
  have hSame : retainedLinearisingHpi hG Ω' V J ν' = retainedLinearisingHpi hG Ω V J ν := by
    simp only [retainedLinearisingHpi, LinearMap.comp_apply, retainedLayerExtendL_eq]
    rw [hExt]
    exact hLift _ hν'
  have hFix : ν = retainedConstraintRemainder Ω V (A - retainedLinearisingHpi hG Ω V J ν) := by
    funext c
    let c' : retainedLayerBonds S Ω' := ⟨c.val, retained_nested_layer_subset hNested c.property⟩
    have he := congrFun hFix' c'
    change ν' c' = retainedConstraintRemainder Ω' V (A - retainedLinearisingHpi hG Ω' V J ν') c' at he
    rw [hSame] at he
    exact he
  obtain ⟨ν₀, _, hUniq⟩ := hC.fixed A hA
  have hν : ν = C A := (hUniq ν ⟨hNorm, hFix⟩).trans (hUniq (C A) (hC.solves A hA)).symm
  exact ⟨hExt.symm.trans (congrArg (extendLayerData S) hν), hν'⟩

private theorem retained_nested_potential_values (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hWide : S.IsWide Ω) (hWide' : S.IsWide Ω') (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (V : Cfg) (J : Forms) (C : Forms → Rows[Ω]) (C' : Forms → Rows[Ω']) (A : Forms)
    (hLift : ∀ μ : LBond S → Mat, RetainedDirichletLayerSupport Ω μ →
      dirichletHpi hG Ω' V J μ = dirichletHpi hG Ω V J μ)
    (hData : extendLayerData S (C' A) = extendLayerData S (C A)) :
    retainedNestedDirichletTransform hG Ω' V J C' A = retainedNestedDirichletTransform hG Ω V J C A ∧
    retainedPotential hG Ω' V J C' A = retainedPotential hG Ω V J C A := by
  let H := retainedLinearisingHpi hG Ω V J
  let H' := retainedLinearisingHpi hG Ω' V J
  let K := retainedConstraintQuadratic Ω V A A
  let K' := retainedConstraintQuadratic Ω' V A A
  have hCompare (u : Rows[Ω]) (u' : Rows[Ω']) (he : extendLayerData S u' = extendLayerData S u) :
      H' u' = H u := by
    dsimp only [H, H']
    simp only [retainedLinearisingHpi, LinearMap.comp_apply, retainedLayerExtendL_eq]
    rw [he]
    exact hLift _ (fun c hc => extendLayerData_zero S _ hc)
  have hK : extendLayerData S K' = extendLayerData S K :=
    (retained_nested_quadratic_extension Ω' hWide' hRM V A A).trans
      (retained_nested_quadratic_extension Ω hWide hRM V A A).symm
  have hLin := hCompare (C A) (C' A) hData
  have hQuad := hCompare K K' hK
  have hThird : H' (C' A - K') = H (C A - K) := by rw [map_sub, map_sub, hLin, hQuad]
  constructor
  · change A - H' (C' A) = A - H (C A)
    rw [hLin]
  · unfold retainedPotential Vpot
    dsimp only
    change -pair1 (aC S) (H' (C' A - K')) J -
        pair1 (aC S) A (hessOp (aC S) hG V (H' (C' A))) +
        (1 / 2 : ℂ) * pair1 (aC S) (H' (C' A)) (hessOp (aC S) hG V (H' (C' A))) +
        V0 (aC S) hG V (A - H' (C' A)) =
      -pair1 (aC S) (H (C A - K)) J -
        pair1 (aC S) A (hessOp (aC S) hG V (H (C A))) +
        (1 / 2 : ℂ) * pair1 (aC S) (H (C A)) (hessOp (aC S) hG V (H (C A))) +
        V0 (aC S) hG V (A - H (C A))
    rw [hLin, hThird]

omit [NeZero N] in
private theorem retained_nested_bond_cut_compress (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hNested : Ω ⊆ Ω') (f : Forms) :
    retainedDirichletBondCut Ω (piF1 hG (D[Ω']) f) = piF1 hG (D[Ω]) f := by
  funext i x
  change (bondsOf (D[Ω]) i).indicator
      ((bondsOf (D[Ω']) i).indicator (fun y => piProj hG (f i y))) x =
    (bondsOf (D[Ω]) i).indicator (fun y => piProj hG (f i y)) x
  by_cases hx : x ∈ bondsOf (D[Ω]) i
  · have h : x ∈ bondsOf (D[Ω']) i := ⟨hNested hx.1, hNested hx.2⟩
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem h, Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

theorem retained_linearising_ball_unique_diff (E : Submodule ℂ Forms) {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℂ {a : E | landauValueNorm (fun _ => 1) (-1) a.val ≤ r} := by
  let L : E →L[ℂ] Forms :=
    (retainedLinearisingFineScale (N := N) S).toContinuousLinearMap.comp E.subtypeL
  have hNorm (a : E) : ‖L a‖ = landauValueNorm (fun _ => 1) (-1) a.val :=
    retainedLinearisingFineScale_norm a.val
  have hs : {a : E | landauValueNorm (fun _ => 1) (-1) a.val ≤ r} =
      L ⁻¹' Metric.closedBall (0 : Forms) r := by
    ext a
    change (landauValueNorm (fun _ => 1) (-1) a.val ≤ r ↔ dist (L a) 0 ≤ r)
    rw [dist_zero_right, hNorm]
  rw [hs]
  apply uniqueDiffOn_convex_of_isRCLikeNormedField
  · exact (convex_closedBall (0 : Forms) r).linear_preimage (L.restrictScalars ℝ).toLinearMap
  · have hOpen : IsOpen (L ⁻¹' Metric.ball (0 : Forms) r) :=
      Metric.isOpen_ball.preimage L.continuous
    have hSub : L ⁻¹' Metric.ball (0 : Forms) r ⊆ L ⁻¹' Metric.closedBall (0 : Forms) r :=
      preimage_mono Metric.ball_subset_closedBall
    refine ⟨0, interior_maximal hSub hOpen ?_⟩
    change dist (L 0) 0 < r
    rw [map_zero, dist_self]
    exact hr

private theorem retained_nested_potential_gradient_eq (hG : G.LieInput) {Ω Ω' : Set Torus}
    (V : Cfg) (J : Forms) {B θ c₄ κ κ' : ℝ}
    (C : Forms → Rows[Ω]) (C' : Forms → Rows[Ω'])
    (hC : RetainedLinearisingPairAt Ω V (retainedLinearisingHpi hG Ω V J) B θ c₄ κ κ' C)
    (hC' : RetainedLinearisingPairAt Ω' V (retainedLinearisingHpi hG Ω' V J) B θ c₄ κ κ' C') :
    let r₃ := retainedLinearisingRadius S.L c₄ κ κ' B
    0 < r₃ →
    (∀ A : Forms, landauValueNorm (fun _ => 1) (-1) A ≤ r₃ →
      retainedPotential hG Ω' V J C' A = retainedPotential hG Ω V J C A) →
    ∀ a : Lie[hG], landauValueNorm (fun _ => 1) (-1) a.val ≤ r₃ →
      retainedPotentialGradient hG (fun x => retainedPotential hG Ω' V J C' x.val) a =
        retainedPotentialGradient hG (fun x => retainedPotential hG Ω V J C x.val) a := by
  intro r₃ hr₃ hEq a ha
  let s := {x : Lie[hG] | landauValueNorm (fun _ => 1) (-1) x.val ≤ r₃}
  let f (x : Lie[hG]) := retainedPotential hG Ω V J C x.val
  let f' (x : Lie[hG]) := retainedPotential hG Ω' V J C' x.val
  have he : Set.EqOn f f' s := fun x hx => (hEq x.val hx).symm
  have hCₐ : AnalyticAt ℂ (fun x : Lie[hG] => C x.val) a :=
    (hC.analytic a.val ha).comp ((lieForms hG).subtypeL.analyticAt a)
  have hCₐ' : AnalyticAt ℂ (fun x : Lie[hG] => C' x.val) a :=
    (hC'.analytic a.val ha).comp ((lieForms hG).subtypeL.analyticAt a)
  have hAnalytic : AnalyticAt ℂ f a :=
    retainedPotential_Vpot_analytic hG Ω V J (retainedLinearisingHpi hG Ω V J)
      C (hessLin (aC S) hG (aC_ne S) V) hCₐ
  have hAnalytic' : AnalyticAt ℂ f' a :=
    retainedPotential_Vpot_analytic hG Ω' V J (retainedLinearisingHpi hG Ω' V J)
      C' (hessLin (aC S) hG (aC_ne S) V) hCₐ'
  have hDiff : UniqueDiffOn ℂ s := retained_linearising_ball_unique_diff (lieForms hG) hr₃
  have hDeriv : fderiv ℂ f' a = fderiv ℂ f a :=
    hDiff.eq (show a ∈ s from ha)
      (hAnalytic'.differentiableAt.hasFDerivAt.hasFDerivWithinAt.congr' he ha)
      hAnalytic.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  change retainedPotentialGradient hG f' a = retainedPotentialGradient hG f a
  rw [← retainedPotentialGradientL_apply, ← retainedPotentialGradientL_apply, hDeriv]

/-- Clause (iii) at the supported linearising transformations. -/
theorem retained_nested_dirichlet_linearising (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hNested : Ω ⊆ Ω') (hWide : S.IsWide Ω) (hWide' : S.IsWide Ω')
    (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (V : Cfg) (J : Forms)
    {B θ c₄ κ κ' : ℝ} (C : Forms → Rows[Ω]) (C' : Forms → Rows[Ω'])
    (hOperators : RetainedNestedDirichletOperatorsAt hG Ω Ω' V J)
    (hC : RetainedLinearisingPairAt Ω V (retainedLinearisingHpi hG Ω V J) B θ c₄ κ κ' C)
    (hC' : RetainedLinearisingPairAt Ω' V (retainedLinearisingHpi hG Ω' V J) B θ c₄ κ κ' C')
    (hr₃ : 0 < retainedLinearisingRadius S.L c₄ κ κ' B) :
    RetainedNestedDirichletLinearisingAt hG Ω Ω' V J (retainedLinearisingRadius S.L c₄ κ κ' B) C C' := by
  let hLift (μ : LBond S → Mat) (hμ : RetainedDirichletLayerSupport Ω μ) :=
    (hOperators.1 μ hμ).1
  have hData := retained_nested_linearising_data hG hNested hWide hRM V J C C' hLift hC hC' hr₃.le
  have hValues (A : Forms) (hA : landauValueNorm (fun _ => 1) (-1) A ≤ retainedLinearisingRadius S.L c₄ κ κ' B) :=
    retained_nested_potential_values hG hWide hWide' hRM V J C C' A hLift (hData A hA).1
  intro A hA hSmall
  have hLie : A ∈ Lie[hG] := hA ▸ QLieC.piF1_mem hG (D[Ω]) A
  let a : Lie[hG] := ⟨A, hLie⟩
  have hProj : retainedLieProjection hG A = a := retainedLieProjection_self hG a
  have hGrad := retained_nested_potential_gradient_eq hG V J C C' hC hC' hr₃
    (fun X hX => (hValues X hX).2) a hSmall
  refine ⟨(hData A hSmall).1, (hData A hSmall).2, (hValues A hSmall).1, (hValues A hSmall).2, ?_⟩
  unfold retainedNestedDirichletGradient
  rw [hProj, hGrad, retained_nested_bond_cut_compress hG hNested]

theorem retained_nested_projected_green_supported (hG : G.LieInput) (Ω : Set Torus)
    (V : Cfg) (J f : Forms) :
    piF1 hG (D[Ω]) (retainedSecondProjectedGreen hG Ω V J f) =
      retainedSecondProjectedGreen hG Ω V J f := by
  let F := dirichletGc hG Ω V J
  let Q := Qseq S (fun _ => True) logM V
  let Qs := QseqStar S (fun _ => True) logM V
  let P := piF1 hG (D[Ω])
  have hP (g : Forms) : P (F g) = F g := P_cinv (piF1_idem hG (D[Ω])) g
  change P (F f - F (Qs (retainedLayerInverseL hG Ω V F (Q (F f))))) =
    F f - F (Qs (retainedLayerInverseL hG Ω V F (Q (F f))))
  rw [map_sub, hP, hP]

theorem retained_nested_projected_green_compress (hG : G.LieInput) (Ω : Set Torus)
    (V : Cfg) (J f : Forms) :
    retainedSecondProjectedGreen hG Ω V J (piF1 hG (D[Ω]) f) =
      retainedSecondProjectedGreen hG Ω V J f := by
  let F := dirichletGc hG Ω V J
  let Q := Qseq S (fun _ => True) logM V
  let Qs := QseqStar S (fun _ => True) logM V
  let P := piF1 hG (D[Ω])
  have hP : F (P f) = F f := cinv_P (piF1_idem hG (D[Ω])) f
  change F (P f) - F (Qs (retainedLayerInverseL hG Ω V F (Q (F (P f))))) =
    F f - F (Qs (retainedLayerInverseL hG Ω V F (Q (F f))))
  rw [hP]

private theorem retained_nested_projected_green_cut (hG : G.LieInput) (Ω : Set Torus)
    (V : Cfg) (J f : Forms) :
    retainedSecondProjectedGreen hG Ω V J (retainedDirichletBondCut Ω f) =
      retainedSecondProjectedGreen hG Ω V J f := by
  rw [← retained_nested_projected_green_compress hG Ω V J (retainedDirichletBondCut Ω f),
    retained_nested_compress_bond_cut hG Ω f, retained_nested_projected_green_compress hG Ω V J f]

theorem retained_nested_value_sum_bound (V : Cfg) (a : ℝ) (A B : Forms)
    (hA : landauFieldNorm V (fun _ => 1) A ≤ a)
    (hB : landauFieldNorm V (fun _ => 1) B ≤ a) :
    landauValueNorm (fun _ => 1) (-1) (A + B) ≤ 2 * a := by
  exact (le_max_left _ _).trans
    ((landauFieldNorm_add_le V _ (fun _ => zero_le_one) A B).trans
      ((add_le_add hA hB).trans_eq (by ring)))

set_option maxRecDepth 4096 in
/-- The supported fixed point on the larger domain solves the same
physical equation on the smaller domain, with the same reconstruction. -/
theorem retained_nested_dirichlet_solutions (hG : G.LieInput) {Ω Ω' : Set Torus}
    (hNested : Ω ⊆ Ω') (V : Cfg) (J : Forms) {r₃ a₅ : ℝ} (hRadius : 2 * a₅ ≤ r₃)
    (C : Forms → Rows[Ω]) (C' : Forms → Rows[Ω']) (F F' : Forms → Forms → Forms)
    (hOps : RetainedNestedDirichletOperatorsAt hG Ω Ω' V J)
    (hQuad : dirichletDelta2 hG Ω V J = dirichletDelta2 hG Ω' V J)
    (hLin : RetainedNestedDirichletLinearisingAt hG Ω Ω' V J r₃ C C')
    (hFixed : RetainedNestedDirichletFixedPointData hG Ω V J a₅ C F)
    (hFixed' : RetainedNestedDirichletFixedPointData hG Ω' V J a₅ C' F') :
    RetainedNestedDirichletSolutionsAt hG Ω Ω' V J a₅ C C' F F' := by
  let P := piF1 hG (D[Ω])
  let P' := piF1 hG (D[Ω'])
  let Gc := retainedSecondProjectedGreen hG Ω V J
  let Gc' := retainedSecondProjectedGreen hG Ω' V J
  let n := landauFieldNorm V (fun _ => 1)
  have hDom : D[Ω] ⊆ D[Ω'] := fun _ hx => hNested hx
  have hExtend (A : Forms) (hA : P A = A) : P' A = A := by
    have h : P' (P A) = P A := LinearMap.congr_fun (piF1_nested hG hDom).1 A
    rwa [hA] at h
  have hGreen (g : Forms) : Gc' g = Gc (retainedDirichletBondCut Ω g) := hOps.2.2.1 g
  have hGreenSupp (g : Forms) : P (Gc' g) = Gc' g := by
    rw [hGreen]
    exact retained_nested_projected_green_supported hG Ω V J _
  have hAdd (A B : Forms) (ha : P A = A) (hb : P B = B) : P (A + B) = A + B := by
    rw [map_add, ha, hb]
  have hMap (B f A : Forms) (hB : P B = B) (hA : P A = A) (hnB : n B ≤ a₅) (hnA : n A ≤ a₅) :
      retainedNestedDirichletFixedMap hG Ω' V J C' B f A =
        retainedNestedDirichletFixedMap hG Ω V J C B f A := by
    have hSum := (retained_nested_value_sum_bound V a₅ A B hnA hnB).trans hRadius
    have hGrad := (hLin (A + B) (hAdd A B hA hB) hSum).2.2.2.2
    change (-f) + Gc' (dirichletDelta2 hG Ω' V J B) -
        Gc' (retainedNestedDirichletGradient hG Ω' V J C' (A + B)) =
      (-f) + Gc (dirichletDelta2 hG Ω V J B) -
        Gc (retainedNestedDirichletGradient hG Ω V J C (A + B))
    rw [hGreen, hGreen, hGrad, ← hQuad]
    rw [retained_nested_projected_green_cut hG Ω V J]
  have hFixEq (B f : Forms) (hB : P B = B) (hf : P f = f) (hnB : n B ≤ a₅) (hnf : n f ≤ a₅ / 4) :
      F' B f = F B f := by
    obtain ⟨_, hFn, hFfix, _⟩ := hFixed' B f (hExtend B hB) (hExtend f hf) hnB hnf
    have hFSupp : P (F' B f) = F' B f := by
      let g := dirichletDelta2 hG Ω' V J B
      let p := retainedNestedDirichletGradient hG Ω' V J C' (F' B f + B)
      change (-f) + Gc' g - Gc' p = F' B f at hFfix
      rw [← hFfix, map_sub, map_add, map_neg, hf, hGreenSupp g, hGreenSupp p]
    have hSame := hMap B f (F' B f) hB hFSupp hnB hFn
    exact (hFixed B f hB hf hnB hnf).2.2.2 (F' B f) hFSupp hFn (hSame.symm.trans hFfix)
  have hSolution (μ : LBond S → Mat) (f : Forms) (hμ : RetainedDirichletLayerSupport Ω μ)
      (hf : P f = f) (hB : n (dirichletH0 hG Ω V μ) ≤ a₅) (hnf : n f ≤ a₅ / 4) :
      retainedNestedDirichletSolution hG Ω' V J C' F' μ f =
        retainedNestedDirichletSolution hG Ω V J C F μ f := by
    let B := dirichletH0 hG Ω V μ
    have hL := hOps.1 μ hμ
    have hB₀ : P B = B := hL.2.2.2
    have hA := hFixed B f hB₀ hf hB hnf
    have hEq := hFixEq B f hB₀ hf hB hnf
    have hSum := (retained_nested_value_sum_bound V a₅ (F B f) B hA.2.1 hB).trans hRadius
    have hTrans := (hLin (F B f + B) (hAdd _ _ hA.1 hB₀) hSum).2.2.1
    unfold retainedNestedDirichletSolution
    dsimp only
    rw [hL.2.1, hEq]
    exact hTrans
  refine ⟨hFixEq, hSolution, ?_⟩
  intro μ hμ hB hSource
  exact (hSolution μ (Gc' J) hμ (hGreenSupp J) hB hSource).trans
    (congrArg (retainedNestedDirichletSolution hG Ω V J C F μ) (hGreen J))

/-- The nested Dirichlet domain lemma with the checked physical
single-domain fixed-point equations. -/
theorem retained_nested_dirichlet (hG : G.LieInput) :
    RetainedNestedDirichletTheorem (S := S) hG := by
  intro Ω Ω' hNested hWide hWide' hRM V J hPair hPair'
  have hOps := retained_nested_dirichlet_operators hG hNested hWide hRM V J hPair hPair'
  refine ⟨hOps, ?_⟩
  intro B θ c₄ κ κ' a₅ C C' r₃ hr₃ _ hRadius hC hC'
  have hLin := retained_nested_dirichlet_linearising hG hNested hWide hWide' hRM V J C C' hOps hC hC' hr₃
  refine ⟨hLin, ?_⟩
  intro F F' hFixed hFixed'
  have hQuad := retained_nested_second_precision hG hWide hRM V J (fun μ hμ => (hOps.1 μ hμ).1)
  exact retained_nested_dirichlet_solutions hG hNested V J hRadius.le C C' F F'
    hOps hQuad hLin hFixed hFixed'

omit [NeZero N] in
theorem retained_nested_layer_cut_eq (Ω : Set Torus) (μ : LBond S → Mat)
    (hμ : RetainedDirichletLayerSupport Ω μ) : retainedDirichletLayerCut Ω μ = μ := by
  funext c
  by_cases hc : c ∈ retainedLayerBonds S Ω
  · simp only [retainedDirichletLayerCut, extendLayerData, dite_eq_left hc]
  · rw [retainedDirichletLayerCut, extendLayerData_zero S _ hc, hμ c hc]

omit [NeZero N] in
private theorem retained_nested_mem_fine_space (hG : G.LieInput) (Ω : Set Torus) (A : Forms)
    (hA : piF1 hG (D[Ω]) A = A) : A ∈ Space[hG,Ω] :=
  ⟨A, hA⟩

omit [NeZero N] in
private theorem retained_nested_fixed_of_fine_space (hG : G.LieInput) (Ω : Set Torus)
    (A : Space[hG,Ω]) : piF1 hG (D[Ω]) A.val = A.val := by
  obtain ⟨u, hu⟩ := A.property
  rw [← hu, piF1_idem]

/-- The actual retained lifts and projected Green as operators on
the supported fine space used by the triple fixed-point theorem. -/
def retainedNestedDirichletTriple (hG : G.LieInput) (Ω : Set Torus) (V : Cfg) (J : Forms) :
    RetainedTripleOperators hG Ω := by
  let H := retainedLinearisingHpi hG Ω V J
  let H₀ := dirichletH0 hG Ω V ∘ₗ retainedLayerExtendL Ω
  let Gc := retainedSecondProjectedGreen hG Ω V J
  exact
    { H := H.codRestrict (Space[hG,Ω]) fun ν =>
        retained_nested_mem_fine_space hG Ω (H ν) (P_cinv (piF1_idem hG (D[Ω])) _)
      H₀ := H₀.codRestrict (Space[hG,Ω]) fun ν =>
        retained_nested_mem_fine_space hG Ω (H₀ ν) (P_cinv (piF1_idem hG (D[Ω])) _)
      green := (Gc ∘ₗ (Space[hG,Ω]).subtype).codRestrict (Space[hG,Ω]) fun f =>
        retained_nested_mem_fine_space hG Ω (Gc f.val) (retained_nested_projected_green_supported hG Ω V J f.val) }

private theorem retained_nested_layer_scaling_lie_projection (hG : G.LieInput) (Ω : Set Torus)
    (ν : Rows[Ω]) :
    retainedLayerScale hG (piFun hG (retainedLayerBonds S Ω) ν) = retainedLayerScale hG ν := by
  apply PiLp.ext
  intro c
  apply Subtype.ext
  change flat (piProj hG ((c.val.ac : ℂ) • piProj hG (ν c))) =
    flat (piProj hG ((c.val.ac : ℂ) • ν c))
  simp only [proj_smul, piProj_idem]

/-- The actual layer inverse already projects its source onto the
Lie algebra, so the triple lift and the physical lift coincide. -/
theorem retained_nested_triple_lift_eq (hG : G.LieInput) (Ω : Set Torus) (V : Cfg) (J : Forms) :
    retainedTripleLift hG Ω (retainedNestedDirichletTriple hG Ω V J) =
      retainedLinearisingHpi hG Ω V J := by
  let F := dirichletGpi S hG (data[Ω,V,J])
  apply LinearMap.ext
  intro ν
  let ν₀ := piFun hG (retainedLayerBonds S Ω) ν
  have hInv : retainedLayerInverseL hG Ω V F (extendLayerData S ν₀) =
      retainedLayerInverseL hG Ω V F (extendLayerData S ν) := by
    rw [retained_nested_layer_inverse_extend hG Ω V F ν₀,
      retained_nested_layer_inverse_extend hG Ω V F ν]
    simp only [retainedLayerGreenSolve_apply, ν₀, retained_nested_layer_scaling_lie_projection hG Ω]
  change F (QseqStar S (fun _ => True) logM V
        (retainedLayerInverseL hG Ω V F (retainedLayerExtendL Ω ν₀))) =
    F (QseqStar S (fun _ => True) logM V (retainedLayerInverseL hG Ω V F (retainedLayerExtendL Ω ν)))
  rw [retainedLayerExtendL_eq, retainedLayerExtendL_eq, hInv]

set_option maxRecDepth 4096 in
private theorem retained_nested_triple_quadratic (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (V : Cfg) (J : Forms) :
    retainedTripleQuadraticOperator hG Ω V J (retainedNestedDirichletTriple hG Ω V J) =
      dirichletDelta2 hG Ω V J := by
  let B := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let H := dirichletHpi hG Ω V J
  let C := C2 S (fun _ => True) logM V
  let L := retainedLinearisingHpi hG Ω V J
  let K₁ : LinearMap.BilinForm ℂ Forms :=
    (2 : ℂ) • (C.compr₂ (B.flip J ∘ₗ L ∘ₗ retainedLayerRestrictL Ω))
  let K₂ : LinearMap.BilinForm ℂ Forms :=
    C.compr₂ ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG Ω V J))
  have hK : K₁ = K₂ := by
    apply LinearMap.ext
    intro A
    apply LinearMap.ext
    intro A'
    let ν := C A A'
    have hν : RetainedDirichletLayerSupport Ω ν :=
      retained_nested_quadratic_layer_support Ω hWide hRM V A A'
    have hU : L (retainedLayerRestrictL Ω ν) = H ν := by
      simp only [L, retainedLinearisingHpi, LinearMap.comp_apply, retainedLayerExtendL_eq]
      exact congrArg H (retained_nested_layer_cut_eq Ω ν hν)
    have hT : pairLB S N (dirichletHpiTransposeCurrent hG Ω V J) ν = B J (H ν) :=
      transpose_spec _ _ _ _ _ _
    change (2 : ℂ) * B (L (retainedLayerRestrictL Ω ν)) J =
      (2 : ℂ) * pairLB S N (dirichletHpiTransposeCurrent hG Ω V J) ν
    rw [hU, hT, show B (H ν) J = B J (H ν) from pairForm1_symm _ _ _]
  have hLift : retainedTripleLift hG Ω (retainedNestedDirichletTriple hG Ω V J) = L :=
    retained_nested_triple_lift_eq hG Ω V J
  unfold retainedTripleQuadraticOperator dirichletDelta2
  dsimp only
  rw [hLift]
  change symOp B (pairForm1_nondegenerate (a0_pos S)) K₁ =
    symOp B (pairForm1_nondegenerate (a0_pos S)) K₂
  rw [hK]

set_option maxRecDepth 4096 in
/-- The actual point 25 triple equation in ambient coordinates. -/
theorem retained_nested_triple_fixed_map_coe (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (V : Cfg) (J : Forms)
    (C : Forms → Rows[Ω]) (B f A : Space[hG,Ω]) :
    (retainedTripleFixedMap hG Ω V J (retainedNestedDirichletTriple hG Ω V J) C B f A).val =
      retainedNestedDirichletFixedMap hG Ω V J C B.val f.val A.val := by
  let op := retainedNestedDirichletTriple hG Ω V J
  let Gc := retainedSecondProjectedGreen hG Ω V J
  let P := piF1 hG (D[Ω])
  have hPot : retainedTriplePotential hG Ω V J op C = retainedPotential hG Ω V J C := by
    funext u
    unfold retainedTriplePotential retainedPotential
    dsimp only
    rw [retained_nested_triple_lift_eq hG Ω V J]
  have hGrad : (retainedTripleGradient hG Ω V J op C (A + B)).val =
      retainedNestedDirichletGradient hG Ω V J C (A.val + B.val) := by
    change P (retainedPotentialGradient hG (fun W => retainedTriplePotential hG Ω V J op C W.val)
      (retainedLieProjection hG (A.val + B.val))) = _
    rw [hPot]
    rfl
  have hQuad : retainedTripleQuadraticOperator hG Ω V J op = dirichletDelta2 hG Ω V J :=
    retained_nested_triple_quadratic hG Ω hWide hRM V J
  change (-f.val) + Gc (P (retainedTripleQuadraticOperator hG Ω V J op B.val)) -
      Gc (retainedTripleGradient hG Ω V J op C (A + B)).val =
    (-f.val) + Gc (dirichletDelta2 hG Ω V J B.val) -
      Gc (retainedNestedDirichletGradient hG Ω V J C (A.val + B.val))
  rw [hQuad, hGrad, retained_nested_projected_green_compress hG Ω V J]

/-- Pass the supported equation and uniqueness from the physical
triple to the nested comparison without changing the fixed point. -/
theorem retained_nested_fixed_point_data_of_triple (hG : G.LieInput) (Ω : Set Torus)
    (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM) (V : Cfg) (J : Forms)
    (C : Forms → Rows[Ω]) (F : Space[hG,Ω] → Space[hG,Ω] → Space[hG,Ω]) (a₅ : ℝ)
    (hFixed : ∀ B f : Space[hG,Ω], landauFieldNorm V (fun _ => 1) B.val ≤ a₅ →
      landauFieldNorm V (fun _ => 1) f.val ≤ a₅ / 4 →
      let Φ := retainedTripleFixedMap hG Ω V J (retainedNestedDirichletTriple hG Ω V J) C B f
      landauFieldNorm V (fun _ => 1) (F B f).val ≤ a₅ ∧ Φ (F B f) = F B f ∧
      ∀ A : Space[hG,Ω], landauFieldNorm V (fun _ => 1) A.val ≤ a₅ → Φ A = A → A = F B f) :
    RetainedNestedDirichletFixedPointData hG Ω V J a₅ C
      (fun B f => (F (retainedTripleCompress hG Ω B) (retainedTripleCompress hG Ω f)).val) := by
  unfold RetainedNestedDirichletFixedPointData
  dsimp only
  intro B f hB hf hBn hfn
  let B₀ := retainedTripleCompress hG Ω B
  let f₀ := retainedTripleCompress hG Ω f
  let w := F B₀ f₀
  have hB₀ : B₀.val = B := hB
  have hf₀ : f₀.val = f := hf
  obtain ⟨hw, hEq, hUniq⟩ := hFixed B₀ f₀ (hB₀.symm ▸ hBn) (hf₀.symm ▸ hfn)
  have hΦ (a : Space[hG,Ω]) :
      (retainedTripleFixedMap hG Ω V J (retainedNestedDirichletTriple hG Ω V J) C B₀ f₀ a).val =
        retainedNestedDirichletFixedMap hG Ω V J C B f a.val := by
    rw [retained_nested_triple_fixed_map_coe hG Ω hWide hRM V J C, hB₀, hf₀]
  refine ⟨retained_nested_fixed_of_fine_space hG Ω w, hw, ?_, ?_⟩
  · rw [← hΦ w]
    exact congrArg Subtype.val hEq
  · intro A hA hAn hAFix
    let a := retainedTripleCompress hG Ω A
    have ha : a.val = A := hA
    have hFixA : retainedTripleFixedMap hG Ω V J (retainedNestedDirichletTriple hG Ω V J) C B₀ f₀ a = a := by
      apply Subtype.ext
      rw [hΦ a, ha, hAFix]
    exact ha.symm.trans (congrArg Subtype.val (hUniq a (ha.symm ▸ hAn) hFixA))

/-- The reconstructed solution in the triple's supported coordinates
is the physical reconstruction used in the nested comparison. -/
theorem retained_nested_triple_solution_coe (hG : G.LieInput) (Ω : Set Torus)
    (V : Cfg) (J : Forms) (C : Forms → Rows[Ω])
    (F : Space[hG,Ω] → Space[hG,Ω] → Space[hG,Ω]) (ν : Rows[Ω]) (f : Space[hG,Ω]) :
    (retainedTripleSolution hG Ω (retainedNestedDirichletTriple hG Ω V J) C F ν f).val =
      retainedNestedDirichletSolution hG Ω V J C
        (fun B f => (F (retainedTripleCompress hG Ω B) (retainedTripleCompress hG Ω f)).val)
        (extendLayerData S ν) f.val := by
  let op := retainedNestedDirichletTriple hG Ω V J
  let B := op.H₀ ν
  have hB : B.val = dirichletH0 hG Ω V (extendLayerData S ν) := by
    change dirichletH0 hG Ω V (retainedLayerExtendL Ω ν) = _
    rw [retainedLayerExtendL_eq]
  have hf : retainedTripleCompress hG Ω f.val = f :=
    Subtype.ext (retained_nested_fixed_of_fine_space hG Ω f)
  have hBC : retainedTripleCompress hG Ω B.val = B :=
    Subtype.ext (retained_nested_fixed_of_fine_space hG Ω B)
  unfold retainedNestedDirichletSolution
  dsimp only
  rw [← hB, hf, hBC]
  rfl

/-- Extract the single-domain data for the nested comparison from
Proposition 25 at the physical triple. -/
theorem retained_nested_fixed_point_data_from_point25 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hG : G.LieInput) (Ω : Set Torus) (hWide : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (U : Cfg) (q₀ : E) (X : E → Forms) (s : E → Form2 N (SequenceAverages.N0 S) × Scalars × Forms)
    (op : E → RetainedTripleOperators hG Ω)
    {β B θ γ c₄ κ κ' a₅ C₇ : ℝ}
    (hTriple : RetainedTripleFixedPointsAt hG Ω U q₀ X s op β B θ γ c₄ κ κ' a₅ C₇) :
    let V := AverageHolo.moveC U (truncD S (D[Ω]) (X q₀))
    let J := retainedTripleSource V (s q₀)
    op q₀ = retainedNestedDirichletTriple hG Ω V J →
    ∃ (C : Forms → Rows[Ω]) (F : Forms → Forms → Forms),
      RetainedNestedDirichletFixedPointData hG Ω V J a₅ C F := by
  intro V J hOp
  obtain ⟨D, _, g, _, F, hFixed, _⟩ := hTriple
  let C (A : Forms) := D (q₀, retainedTripleCompress hG Ω A)
  let Afix (B f : Space[hG,Ω]) := F (q₀, B, f)
  refine ⟨C, fun B f => (Afix (retainedTripleCompress hG Ω B) (retainedTripleCompress hG Ω f)).val,
    retained_nested_fixed_point_data_of_triple hG Ω hWide hRM V J C Afix a₅ ?_⟩
  intro B₀ f hB hf
  obtain ⟨_, _, hn, he, hUnique, _⟩ := hFixed B₀ f hB hf
  dsimp only [Afix]
  refine ⟨hn, ?_, ?_⟩
  · rw [← hOp]
    exact he
  · intro A hA hEq
    rw [← hOp] at hEq
    exact hUnique A hA hEq

end

end CoreLean.WalkLocal
