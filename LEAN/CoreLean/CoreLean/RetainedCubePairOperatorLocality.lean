module

public import CoreLean.RetainedCubePairSetting
public import CoreLean.RetainedDivergenceOperatorChart
public import CoreLean.SFLocalityOps
public import CoreLean.LocalLevels
public import CoreLean.RetainedFluctuationPropagatorGaugeBound

@[expose] public section

/-! Dependence of the actual retained pair operators on the cube collar. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators SFBounds SmallFieldBlocks
  BlockFormDirichlet PairConcrete CompressedInverse MultiscaleAverages SFLocality ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "D[" ΩD "]" => S.ef ⁻¹' ΩD
set_option quotPrecheck false in
local notation "data[" ΩD "," V "," J "]" =>
  (⟨fun _ => True, logM, V, J, 1, D[ΩD]⟩ : Data S N)

/-- All actual Landau and second-equation operators at two retained
pairs coincide. The comparison fixes the sequence and domain. -/
def RetainedPairOperatorEquality (hG : G.LieInput) (ΩD : Set Torus)
    (V V' : Cfg) (J J' : Forms) : Prop :=
  let d := data[ΩD,V,J]
  let d' := data[ΩD,V',J']
  dirichletGaugeFunction S hG d = dirichletGaugeFunction S hG d' ∧
  dirichletPcal hG d = dirichletPcal hG d' ∧
  dirichletPcalT hG d = dirichletPcalT hG d' ∧
  dirichletDeltaPi S hG d = dirichletDeltaPi S hG d' ∧
  dirichletGpi S hG d = dirichletGpi S hG d' ∧
  dirichletHpi hG ΩD V J = dirichletHpi hG ΩD V' J' ∧
  dirichletDelta2 hG ΩD V J = dirichletDelta2 hG ΩD V' J' ∧
  dirichletDelta2pi hG ΩD V J = dirichletDelta2pi hG ΩD V' J' ∧
  dirichletG1 hG ΩD V J = dirichletG1 hG ΩD V' J' ∧
  dirichletH1 hG ΩD V J = dirichletH1 hG ΩD V' J' ∧
  dirichletH0 hG ΩD V = dirichletH0 hG ΩD V' ∧
  dirichletGc hG ΩD V J = dirichletGc hG ΩD V' J' ∧
  retainedSecondProjectedGreen hG ΩD V J = retainedSecondProjectedGreen hG ΩD V' J'

/-- The locality conclusion of the cube setting for a cube containing
the retained collar with the margin already proved in the cube theorem. -/
def RetainedCubePairOperatorLocalityTheorem (hG : G.LieInput) : Prop :=
  ∀ (ΩD : Set Torus) (Q : Set Fine), S.IsWide ΩD → 2 ≤ S.mM →
    2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    (∀ x ∈ nearD S (D[ΩD]), ∀ z, Blocks.dinf z x ≤ 2 → z ∈ Q) →
  ∀ (V V' : Cfg) (J J' : Forms),
    (∀ i x, x ∈ Q → x + unit _ i ∈ Q → V i x = V' i x ∧ J i x = J' i x) →
    RetainedPairOperatorEquality hG ΩD V V' J J'

omit [NeZero N] in
private theorem retained_pair_scalar_source_local (hG : G.LieInput) (D : Set Fine) (V V' : Cfg)
    (hV : ∀ i x, x ∈ nearD S D → V i x = V' i x) (A : Forms) :
    piF0 hG D (Ds1L (aC S) V A) = piF0 hG D (Ds1L (aC S) V' A) := by
  funext x
  change D.indicator (fun y => piProj hG (Ds1L (aC S) V A y)) x =
    D.indicator (fun y => piProj hG (Ds1L (aC S) V' A y)) x
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    have hAt (i : Fin 4) : Dbw (aC S) V i (A i) x = Dbw (aC S) V' i (A i) x := by
      simp only [Dbw, Config.val, Bool.false_eq_true, ite_false, hV i _ (sub_unit_mem_nearD hx i)]
    have h : Ds1L (aC S) V A x = Ds1L (aC S) V' A x := by
      change (∑ i, Dbw (aC S) V i (A i) x) = ∑ i, Dbw (aC S) V' i (A i) x
      exact Finset.sum_congr rfl fun i _ => hAt i
    exact congrArg (piProj hG) h
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

omit [NeZero N] in
private theorem retained_pair_supported_gradient_local (hG : G.LieInput) (D : Set Fine) (V V' : Cfg)
    (hV : ∀ i x, x ∈ nearD S D → V i x = V' i x) (f : Scalars) (hf : piF0 hG D f = f) :
    D0L (aC S) V f = D0L (aC S) V' f := by
  funext i x
  change Dfw (aC S) V i f x = Dfw (aC S) V' i f x
  by_cases hx : x + unit _ i ∈ D
  · have hNear : x ∈ nearD S D := ⟨x + unit _ i, hx,
      by rw [Blocks.dinf_comm]; exact dinf_add_unit x i⟩
    simp only [Dfw, hV i x hNear]
  · have hz := congrFun hf (x + unit _ i)
    change D.indicator (fun y => piProj hG (f y)) (x + unit _ i) = f (x + unit _ i) at hz
    rw [Set.indicator_of_notMem hx] at hz
    simp [Dfw, ← hz, Ad]

/-- The two scalar factors of the gauge projection and its transpose
absorb compression before taking the common local gradient. -/
theorem retained_pair_gauge_locality (hG : G.LieInput) (ΩD : Set Torus) (V V' : Cfg) (J J' : Forms)
    (hV : ∀ i x, x ∈ nearD S (D[ΩD]) → V i x = V' i x)
    (hQp : Qpseq S (fun _ => True) logM V = Qpseq S (fun _ => True) logM V') :
    let d := data[ΩD,V,J]
    let d' := data[ΩD,V',J']
    dirichletGaugeFunction S hG d = dirichletGaugeFunction S hG d' ∧
    dirichletPcal hG d = dirichletPcal hG d' ∧
    dirichletPcalT hG d = dirichletPcalT hG d' := by
  intro d d'
  let D := D[ΩD]
  let P := piF0 hG D
  let F (U : Cfg) := Gp S hG (fun _ => True) logM U 1 D
  let R (U : Cfg) := RsD S hG (fun _ => True) logM U 1 D
  let div (U : Cfg) := Ds1L (aC S) U
  have hF : F V = F V' := Gp_local hG hV hQp 1
  have hR : R V = R V' := RsD_local hG hV hQp 1
  have hRP (U : Cfg) (f : Scalars) : R U (P f) = R U f :=
    retainedFluctuation_RsD_piF0 hG ΩD U f
  have hFP (U : Cfg) (f : Scalars) : F U (P f) = F U f :=
    cinv_P (piF0_idem hG D) f
  have hdiv (A : Forms) : P (div V A) = P (div V' A) :=
    retained_pair_scalar_source_local hG D V V' hV A
  have hφ : dirichletGaugeFunction S hG d = dirichletGaugeFunction S hG d' := by
    apply LinearMap.ext
    intro A
    change F V (R V (div V A)) = F V' (R V' (div V' A))
    rw [← hRP V (div V A), hdiv A, hR, hF, hRP V' (div V' A)]
  refine ⟨hφ, ?_, ?_⟩
  · apply LinearMap.ext
    intro A
    let lam := dirichletGaugeFunction S hG d' A
    have hLam : P lam = lam := dirichletGaugeFunction_supported hG d' A
    have hGrad := retained_pair_supported_gradient_local hG D V V' hV lam hLam
    change A - D0L (aC S) V (dirichletGaugeFunction S hG d A) = A - D0L (aC S) V' lam
    rw [hφ]
    exact congrArg (fun f => A - f) hGrad
  · apply LinearMap.ext
    intro A
    let g := F V' (div V' A)
    have hg : F V (div V A) = g := by
      change F V (div V A) = F V' (div V' A)
      rw [← hFP V (div V A), hdiv A, hF, hFP V' (div V' A)]
    have hRg : P (R V' g) = R V' g := retainedFluctuation_RsD_supported hG ΩD V' g
    change A - D0L (aC S) V (R V (F V (div V A))) = A - D0L (aC S) V' (R V' g)
    rw [hg, hR, retained_pair_supported_gradient_local hG D V V' hV (R V' g) hRg]

omit [NeZero N] in
private theorem retained_pair_scalar_zero_off {D : Set Fine} (hG : G.LieInput)
    (f : Scalars) (hf : piF0 hG D f = f) (x : Fine) (hx : x ∉ D) : f x = 0 := by
  have h := congrFun hf x
  change D.indicator (fun y => piProj hG (f y)) x = f x at h
  rwa [Set.indicator_of_notMem hx, eq_comm] at h

private theorem retained_pair_forward_mem_near {D : Set Fine} {x : Fine} (i : Fin 4)
    (h : x + unit _ i ∈ D) : x ∈ nearD S D :=
  ⟨x + unit _ i, h, (Blocks.dinf_comm x _).trans_le (dinf_add_unit x i)⟩

private theorem retained_pair_gauge_defect_pair_local (hG : G.LieInput) (D : Set Fine)
    (V V' : Cfg) (J J' A : Forms) (l m : Scalars)
    (hV : ∀ i x, x ∈ nearD S D → V i x = V' i x)
    (hJ : ∀ i x, x ∈ nearD S D → J i x = J' i x) (hl : piF0 hG D l = l) :
    pairForm1 (aC S) (defect1 V l A + defect3 (aC S) V l m) J =
      pairForm1 (aC S) (defect1 V' l A + defect3 (aC S) V' l m) J' := by
  rw [pairForm1_apply, pairForm1_apply]
  unfold pair1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pair0
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ nearD S D
  · have hEq :
        (defect1 V l A + defect3 (aC S) V l m) i x =
          (defect1 V' l A + defect3 (aC S) V' l m) i x := by
      have hD : D0 (aC S) V m i x = D0 (aC S) V' m i x := by
        change Dfw (aC S) V i m x = Dfw (aC S) V' i m x
        unfold Dfw
        rw [hV i x hx]
      change (Complex.I • brk (l x) (A i x) -
        Complex.I • brk (A i x) (Ad (V i x) (l (x + unit _ i)))) -
        Complex.I • brk (l x) (D0 (aC S) V m i x) =
        (Complex.I • brk (l x) (A i x) -
        Complex.I • brk (A i x) (Ad (V' i x) (l (x + unit _ i)))) -
        Complex.I • brk (l x) (D0 (aC S) V' m i x)
      rw [hD, hV i x hx]
    rw [hEq, hJ i x hx]
  · have h₀ : l x = 0 :=
      retained_pair_scalar_zero_off hG l hl x (fun hd => hx (mem_nearD_of_mem hd))
    have h₁ : l (x + unit _ i) = 0 :=
      retained_pair_scalar_zero_off hG l hl _ (fun hd => hx (retained_pair_forward_mem_near i hd))
    have hZero (U : Cfg) : (defect1 U l A + defect3 (aC S) U l m) i x = 0 := by
      change (Complex.I • brk (l x) (A i x) -
        Complex.I • brk (A i x) (Ad (U i x) (l (x + unit _ i)))) -
        Complex.I • brk (l x) (D0 (aC S) U m i x) = 0
      rw [h₀, h₁]
      simp [brk, Ad]
    simp only [hZero V, hZero V', zero_mul]

/-- The first correction depends only on the scalar gauge function and
the two entries of the pair on the retained collar. -/
theorem retained_pair_first_correction_locality (hG : G.LieInput) (ΩD : Set Torus) (V V' : Cfg)
    (J J' : Forms) (hV : ∀ i x, x ∈ nearD S (D[ΩD]) → V i x = V' i x)
    (hJ : ∀ i x, x ∈ nearD S (D[ΩD]) → J i x = J' i x) :
    let d := data[ΩD,V,J]
    let d' := data[ΩD,V',J']
    dirichletGaugeFunction S hG d = dirichletGaugeFunction S hG d' →
    dirichletDeltaPi S hG d = dirichletDeltaPi S hG d' := by
  intro d d' hGauge
  let lam := dirichletGaugeFunction S hG d'
  have hLam (A : Forms) : piF0 hG (D[ΩD]) (lam A) = lam A :=
    dirichletGaugeFunction_supported hG d' A
  have hPair (A B : Forms) :=
    retained_pair_gauge_defect_pair_local hG (D[ΩD]) V V' J J' B (lam A) (lam B) hV hJ (hLam A)
  change deltaPiFor S d (dirichletGaugeFunction S hG d) = deltaPiFor S d' lam
  rw [hGauge]
  apply LinearMap.ext
  intro A
  apply sub_eq_zero.mp
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro B
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, deltaPiFor, deltaPiFor, symOp_spec, symOp_spec]
  change (2 : ℂ)⁻¹ * (pairForm1 (aC S) (defect1 V (lam A) B + defect3 (aC S) V (lam A) (lam B)) J +
    pairForm1 (aC S) (defect1 V (lam B) A + defect3 (aC S) V (lam B) (lam A)) J) =
    (2 : ℂ)⁻¹ * (pairForm1 (aC S) (defect1 V' (lam A) B + defect3 (aC S) V' (lam A) (lam B)) J' +
    pairForm1 (aC S) (defect1 V' (lam B) A + defect3 (aC S) V' (lam B) (lam A)) J')
  rw [hPair A B, hPair B A]

omit [NeZero N] in
theorem retained_pair_Bseq_local (V V' : Cfg) (A : Forms)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) :
    ∀ j i x, ConeB (hS S) S.mT S.k (fun μ z => V μ z = V' μ z) j i x →
      Bseq (hS S) S.mT S.k (fun _ => True) logM V A j i x =
        Bseq (hS S) S.mT S.k (fun _ => True) logM V' A j i x := by
  intro j
  induction j with
  | zero => intro i x hx; rfl
  | succ j ih =>
    intro i x hx
    let y := up (hS S) S.mT S.k j x
    let U := Mpow (hS S) S.mT S.k (fun _ => True) logM V j
    let U' := Mpow (hS S) S.mT S.k (fun _ => True) logM V' j
    let B := Bseq (hS S) S.mT S.k (fun _ => True) logM V A j
    let B' := Bseq (hS S) S.mT S.k (fun _ => True) logM V' A j
    have hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j := (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (hn j)
    have hBox (μ : Fin 4) (z : Site (nn (hS S) S.mT S.k j))
        (hz : RelativeAverage.InBoxB y (hS S) i z)
        (hz' : RelativeAverage.InBoxB y (hS S) i (z + unit _ μ)) :
        U μ z = U' μ z ∧ B μ z = B' μ z :=
      ⟨Mpow_local hn V V' j μ z (hx μ z ⟨hz, hz'⟩), ih μ z (hx μ z ⟨hz, hz'⟩)⟩
    change RelativeAverage.relLog U B y i (hS S) = RelativeAverage.relLog U' B' y i (hS S)
    unfold RelativeAverage.relLog
    rw [RelativeAverage.relAvg_local hSize hBox]

/-- The nonlinear relative average reads the same bond cone as its
first variation. -/
theorem retained_pair_relative_average_locality (D : Set Fine) (V V' : Cfg)
    (hWide : WideDom S D) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hV : ∀ i x, x ∈ D → x + unit _ i ∈ D → V i x = V' i x) (c : LBond S) :
    remMap S (fun _ => True) logM V c = remMap S (fun _ => True) logM V' c := by
  have hD (x : Fine) (hx : S.ef x ∈ S.Ω 1) : x ∈ D :=
    hWide x x hx (by rw [dinf_self'']; omega)
  funext A
  obtain ⟨⟨j, t, i⟩, hc⟩ := c
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  obtain ⟨hjk, ht, hend, hn1, hn2⟩ := hc
  obtain ⟨y, rfl⟩ : t ∈ Set.range (Lattices.emb (N := SequenceAverages.N0 S) S.L S.k S.mT) := by
    rw [range_emb S.Lpos (SequenceAverages.N0_eq S)]
    exact T_zero_of_mem S ht
  have hLat : Blocks.InLat S.L j y := (inLat_iff S.Lpos (SequenceAverages.N0_eq S) y).2 ht
  have hRow : (j, y, i) ∈ QB S := by
    simp only [QB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and]
    refine ⟨⟨Nat.lt_succ_of_le hjk, trivial⟩, hLat, ht, ?_, hn1, ?_⟩ <;> rw [bend_eq_step] <;> assumption
  have hCone := coneB_QB S hRM hn hD hWide hRow hj
  exact retained_pair_Bseq_local V V' (aC S • A) hn j i _ <|
    ConeB_mono (fun μ z hz => hV μ z hz.1 hz.2) _ _ _ hCone

/-- The second derivative reads only the retained bonds. -/
theorem retained_pair_quadratic_average_locality_of_bonds (D : Set Fine) (V V' : Cfg)
    (hWide : WideDom S D) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hV : ∀ i x, x ∈ D → x + unit _ i ∈ D → V i x = V' i x) :
    PairConcrete.C2 S (fun _ => True) logM V = PairConcrete.C2 S (fun _ => True) logM V' := by
  apply LinearMap.ext
  intro A
  apply LinearMap.ext
  intro B
  funext c
  change (((2 * c.ac : ℝ) : ℂ))⁻¹ • fderiv ℂ (fderiv ℂ (remMap S (fun _ => True) logM V c)) 0 A B =
    (((2 * c.ac : ℝ) : ℂ))⁻¹ • fderiv ℂ (fderiv ℂ (remMap S (fun _ => True) logM V' c)) 0 A B
  rw [retained_pair_relative_average_locality D V V' hWide hRM hn hV c]

/-- Agreement on the collar also supplies the local quadratic form. -/
theorem retained_pair_quadratic_average_locality (D : Set Fine) (V V' : Cfg)
    (hWide : WideDom S D) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hV : ∀ i x, x ∈ nearD S D → V i x = V' i x) :
    PairConcrete.C2 S (fun _ => True) logM V = PairConcrete.C2 S (fun _ => True) logM V' :=
  retained_pair_quadratic_average_locality_of_bonds D V V' hWide hRM hn
    (fun i x hx _ => hV i x (mem_nearD_of_mem hx))

omit [NeZero N] in
private theorem retained_pair_layer_inverse_local (hG : G.LieInput) (ΩD : Set Torus) (V V' : Cfg)
    (F : Module.End ℂ Forms) (hQ : Qseq S (fun _ => True) logM V = Qseq S (fun _ => True) logM V') :
    retainedLayerInverseL hG ΩD V F = retainedLayerInverseL hG ΩD V' F := by
  have hStar := QseqStar_local hQ
  have hK : retainedLayerGreenKernel hG (ΩD := ΩD) V F =
      retainedLayerGreenKernel hG (ΩD := ΩD) V' F := by
    funext c p
    unfold retainedLayerGreenKernel
    rw [hQ, hStar]
  unfold retainedLayerInverseL retainedLayerGreenSolve
  rw [hK]

private theorem retained_pair_layer_lift_local (hG : G.LieInput) (ΩD : Set Torus) (V V' : Cfg)
    (F : Module.End ℂ Forms) (hQ : Qseq S (fun _ => True) logM V = Qseq S (fun _ => True) logM V') :
    F ∘ₗ QseqStar S (fun _ => True) logM V ∘ₗ retainedLayerInverseL hG ΩD V F =
      F ∘ₗ QseqStar S (fun _ => True) logM V' ∘ₗ retainedLayerInverseL hG ΩD V' F := by
  rw [QseqStar_local hQ, retained_pair_layer_inverse_local hG ΩD V V' F hQ]

omit [NeZero N] in
private theorem retained_pair_supported_current_pair (hG : G.LieInput) (D : Set Fine)
    (J J' A : Forms) (hJ : ∀ i x, x ∈ nearD S D → J i x = J' i x) (hA : piF1 hG D A = A) :
    pairForm1 (aC S) J A = pairForm1 (aC S) J' A := by
  rw [pairForm1_apply, pairForm1_apply]
  unfold pair1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pair0
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ bondsOf D i
  · rw [hJ i x (mem_nearD_of_mem hx.1)]
  · have h := congrFun (congrFun hA i) x
    change (bondsOf D i).indicator (fun y => piProj hG (A i y)) x = A i x at h
    rw [Set.indicator_of_notMem hx] at h
    rw [← h, mul_zero, mul_zero]

private theorem retained_pair_layer_transpose_current_local (hG : G.LieInput) (ΩD : Set Torus)
    (H : (LBond S → Mat) →ₗ[ℂ] Forms) (J J' : Forms)
    (hJ : ∀ i x, x ∈ nearD S (D[ΩD]) → J i x = J' i x)
    (hH : ∀ ν, piF1 hG (D[ΩD]) (H ν) = H ν) :
    transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N) H J =
      transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N) H J' := by
  apply sub_eq_zero.mp
  apply (pairLB_nondegenerate S N).1
  intro ν
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, transpose_spec, transpose_spec]
  exact retained_pair_supported_current_pair hG (D[ΩD]) J J' (H ν) hJ (hH ν)

omit [NeZero N] in
private theorem retained_pair_corrected_inverse_congr (P T T' C : Module.End ℂ Forms)
    (hT : P * T * P = P * T' * P) : cinv P (T - C) = cinv P (T' - C) := by
  apply cinv_congr'
  simp only [mul_sub, sub_mul, hT]
/-- Both entries of the pair may be changed away from the collar
without changing the physical Dirichlet operators. -/
theorem retained_pair_operator_locality (hG : G.LieInput) (ΩD : Set Torus) (V V' : Cfg) (J J' : Forms)
    (hWide : WideDom S (D[ΩD])) (hm : 2 ≤ S.mM)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hV : ∀ i x, x ∈ nearD S (D[ΩD]) → V i x = V' i x)
    (hJ : ∀ i x, x ∈ nearD S (D[ΩD]) → J i x = J' i x) :
    RetainedPairOperatorEquality hG ΩD V V' J J' := by
  let D := D[ΩD]
  let d := data[ΩD,V,J]
  let d' := data[ΩD,V',J']
  let P := piF1 hG D
  let T (U : Cfg) := DeltaAD S hG (fun _ => True) logM U 1 D (aC_ne S)
  let F (U : Cfg) := GsD S hG (fun _ => True) logM U 1 D (aC_ne S)
  let Q (U : Cfg) := Qseq S (fun _ => True) logM U
  let Qs (U : Cfg) := QseqStar S (fun _ => True) logM U
  have hn := hn_of_mM S hm
  have hD (x : Fine) (hx : S.ef x ∈ S.Ω 1) : x ∈ D :=
    hWide x x hx (by rw [dinf_self'']; omega)
  have hVD (i : Fin 4) (x : Fine) (hx : x ∈ D) (_ : x + unit _ i ∈ D) : V i x = V' i x :=
    hV i x (mem_nearD_of_mem hx)
  have hQp := Qpseq_local' hRM hn hD hWide hVD
  have hQ : Q V = Q V' := Qseq_local' hRM hn hD hWide hVD
  have hT : P * T V * P = P * T V' * P := DeltaAD_local hG hV hQp hQ 1 (aC_ne S)
  have hF : F V = F V' := GsD_local hG hV hQp hQ 1 (aC_ne S)
  obtain ⟨hLam, hProj, hProjT⟩ := retained_pair_gauge_locality hG ΩD V V' J J' hV hQp
  have hDeltaPi := retained_pair_first_correction_locality hG ΩD V V' J J' hV hJ hLam
  have hGpi : dirichletGpi S hG d = dirichletGpi S hG d' := by
    change cinv P (T V - dirichletDeltaPi S hG d) = cinv P (T V' - dirichletDeltaPi S hG d')
    rw [hDeltaPi]
    exact retained_pair_corrected_inverse_congr P (T V) (T V') _ hT
  have hHpi : dirichletHpi hG ΩD V J = dirichletHpi hG ΩD V' J' := by
    let L := dirichletGpi S hG d
    let L' := dirichletGpi S hG d'
    change L ∘ₗ Qs V ∘ₗ retainedLayerInverseL hG ΩD V L =
      L' ∘ₗ Qs V' ∘ₗ retainedLayerInverseL hG ΩD V' L'
    have hL : L = L' := hGpi
    rw [hL]
    exact retained_pair_layer_lift_local hG ΩD V V' L' hQ
  have hTranspose : dirichletHpiTransposeCurrent hG ΩD V J =
      dirichletHpiTransposeCurrent hG ΩD V' J' := by
    unfold dirichletHpiTransposeCurrent
    rw [hHpi]
    apply retained_pair_layer_transpose_current_local hG ΩD _ J J' hJ
    intro ν
    exact P_cinv (piF1_idem hG D) _
  have hDelta₂ : dirichletDelta2 hG ΩD V J = dirichletDelta2 hG ΩD V' J' := by
    have hC₂ := retained_pair_quadratic_average_locality D V V' hWide hRM hn hV
    unfold dirichletDelta2
    rw [hC₂, hTranspose]
  have hDelta₂π : dirichletDelta2pi hG ΩD V J = dirichletDelta2pi hG ΩD V' J' := by
    change dirichletPcalT hG d ∘ₗ dirichletDelta2 hG ΩD V J ∘ₗ dirichletPcal hG d =
      dirichletPcalT hG d' ∘ₗ dirichletDelta2 hG ΩD V' J' ∘ₗ dirichletPcal hG d'
    rw [hProjT, hDelta₂, hProj]
  have hG₁ : dirichletG1 hG ΩD V J = dirichletG1 hG ΩD V' J' := by
    change cinv P (T V - (dirichletDeltaPi S hG d + dirichletDelta2pi hG ΩD V J)) =
      cinv P (T V' - (dirichletDeltaPi S hG d' + dirichletDelta2pi hG ΩD V' J'))
    rw [hDeltaPi, hDelta₂π]
    exact retained_pair_corrected_inverse_congr P (T V) (T V') _ hT
  have hH₁ : dirichletH1 hG ΩD V J = dirichletH1 hG ΩD V' J' := by
    unfold dirichletH1
    dsimp only
    rw [hG₁]
    exact retained_pair_layer_lift_local hG ΩD V V' _ hQ
  have hH₀ : dirichletH0 hG ΩD V = dirichletH0 hG ΩD V' := by
    change F V ∘ₗ Qs V ∘ₗ retainedLayerInverseL hG ΩD V (F V) =
      F V' ∘ₗ Qs V' ∘ₗ retainedLayerInverseL hG ΩD V' (F V')
    rw [hF]
    exact retained_pair_layer_lift_local hG ΩD V V' (F V') hQ
  have hGc : dirichletGc hG ΩD V J = dirichletGc hG ΩD V' J' := by
    change cinv P (T V - dirichletDelta2 hG ΩD V J) =
      cinv P (T V' - dirichletDelta2 hG ΩD V' J')
    rw [hDelta₂]
    exact retained_pair_corrected_inverse_congr P (T V) (T V') _ hT
  have hSmall : retainedSecondProjectedGreen hG ΩD V J = retainedSecondProjectedGreen hG ΩD V' J' := by
    have hQ' : Qseq S (fun _ => True) logM V = Qseq S (fun _ => True) logM V' := hQ
    unfold retainedSecondProjectedGreen
    dsimp only
    rw [hGc, QseqStar_local hQ', hQ', retained_pair_layer_inverse_local hG ΩD V V' _ hQ']
  exact ⟨hLam, hProj, hProjT, hDeltaPi, hGpi, hHpi, hDelta₂, hDelta₂π, hG₁, hH₁, hH₀, hGc, hSmall⟩

/-- On a clipped cube sequence the collar inclusion promotes agreement
on the bonds of the cube to equality of the actual pair operators. -/
theorem retained_cube_pair_operator_locality (hG : G.LieInput) :
    RetainedCubePairOperatorLocalityTheorem (S := S) hG := by
  intro ΩD Q hWide hm hRM hCollar V V' J J' hPair
  have hN (i : Fin 4) (x : Fine) (hx : x ∈ nearD S (D[ΩD])) :
      V i x = V' i x ∧ J i x = J' i x :=
    hPair i x (hCollar x hx x (by rw [dinf_self'']; omega))
      (hCollar x hx _ ((dinf_add_unit x i).trans (by decide)))
  exact retained_pair_operator_locality hG ΩD V V' J J'
    (retained_landau_wide_domain_conditions ΩD hWide).1 hm hRM
    (fun i x hx => (hN i x hx).1) (fun i x hx => (hN i x hx).2)

/-- The cube setting and point 21 use the same thresholds. Any current
witness of (S6) on the clipped small-gauge sequence gives the actual
operators, with their dependence on the pair confined to the cube. -/
theorem retained_cube_pair_setting_with_operators (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) {cAvg c₆ cS : ℝ}
    (hcAvg : 0 < cAvg) (hcS : cS ≤ retainedVectorSchauderGaugeCutoff N) :
    ∃ (P : RetainedPropagatorCorollaryParameters S.L) (cPair θ ϱ CQ κ γb CT : ℝ),
      RetainedCubePairSettingTheorem G P cPair cAvg c₆ cS θ ϱ ∧
      (∀ T : SeqDom, RetainedCubePairOperatorLocalityTheorem (S := T) hG) ∧
      ∀ β : ℝ, 0 < β → β < 1 →
      ∃ cDiv Bd : ℝ, 0 < cDiv ∧ cDiv ≤ cPair ∧ 0 < Bd ∧
      ∀ (T : SeqDom) (hL : T.L = S.L) (Ω : Set (Tor (ellT T.L T.mT)))
        (U : Config N (SequenceAverages.N0 T)) (X J : Form1 N (SequenceAverages.N0 T))
        (α εp γ : ℝ),
        let P' : RetainedPropagatorCorollaryParameters T.L := hL.symm ▸ P
        let V := AverageHolo.moveC U (truncD T (T.ef ⁻¹' Ω) X)
        T.mM = P'.size.m_sf →
        (∃ u : Site (SequenceAverages.N0 T) → Matˣ,
          (∀ x, u x ∈ G.carrier) ∧ U = (RelativeAverage.oneC (N := N)).gauge u) →
        RetainedPairSetting (S := T) G Ω U X J P' cPair cAvg c₆ cS θ ϱ 0 α εp β γ →
        γ ≤ cDiv →
        ∃ (K : Form2 N (SequenceAverages.N0 T)) (ψ : Form0 N (SequenceAverages.N0 T))
          (p : Form1 N (SequenceAverages.N0 T)),
          RetainedPairDivergenceWitness (S := T) G V J β γ K ψ p ∧
          RetainedDivergenceOperatorsAt (S := T) hG Ω U X K ψ p P'.rate
            (retainedGlobalBoundConstant T P'.rate (P'.coefficient N)) θ Bd κ γb CT α β γ CQ := by
  obtain ⟨P, cPair, θ, ϱ, CQ, κ, γb, CT, _, _, _, _, _, _, _, _, hDiv⟩ :=
    retained_divergence_operators G hGc hG hconn S hcAvg hcS
  refine ⟨P, cPair, θ, ϱ, CQ, κ, γb, CT,
    retained_cube_pair_setting hG hGc hconn P cPair cAvg c₆ cS θ ϱ hcAvg,
    fun T => retained_cube_pair_operator_locality (S := T) hG, ?_⟩
  intro β hβ hβ₁
  obtain ⟨cDiv, Bd, hcDiv, hcPair, hBd, hAt⟩ := hDiv β hβ hβ₁
  refine ⟨cDiv, Bd, hcDiv, hcPair, hBd, ?_⟩
  intro T hL Ω U X J α εp γ P' V hBlock hGauge hSetting hγc
  obtain ⟨hBackground, _, _, hγ, K, ψ, p, hCurrent⟩ := hSetting
  have hJ : J = landauDivergenceCurrent V K ψ p := hCurrent.2.2.2.2.1
  have hWitness : RetainedPairDivergenceWitness G V (landauDivergenceCurrent V K ψ p) β γ K ψ p :=
    hJ ▸ hCurrent
  exact ⟨K, ψ, p, hCurrent, hAt T hL Ω U X K ψ p 0 α εp γ hγ hγc hBackground
    (Or.inr ⟨hBlock.ge, hGauge⟩) hWitness⟩

end

end CoreLean.WalkLocal
