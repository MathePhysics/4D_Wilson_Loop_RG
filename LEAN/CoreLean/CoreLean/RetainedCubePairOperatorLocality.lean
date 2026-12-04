import CoreLean.RetainedCubePairSetting
import CoreLean.SFLocalityOps
import CoreLean.LocalLevels
import CoreLean.RetainedFluctuationPropagatorGaugeBound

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

private theorem retained_pair_Bseq_local (V V' : Cfg) (A : Forms)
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

/-- The nonlinear remainder reads the same bond cone as its first
variation. Hence its exact second derivative is local as a bilinear form. -/
theorem retained_pair_quadratic_average_locality (D : Set Fine) (V V' : Cfg)
    (hWide : WideDom S D) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (hV : ∀ i x, x ∈ nearD S D → V i x = V' i x) :
    PairConcrete.C2 S (fun _ => True) logM V = PairConcrete.C2 S (fun _ => True) logM V' := by
  have hD (x : Fine) (hx : S.ef x ∈ S.Ω 1) : x ∈ D :=
    hWide x x hx (by rw [Blocks.dinf_self]; omega)
  have hRem (c : LBond S) : remMap S (fun _ => True) logM V c = remMap S (fun _ => True) logM V' c := by
    funext A
    obtain ⟨⟨j, t, i⟩, hc⟩ := c
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rfl
    obtain ⟨hjk, ht, hend, hn1, hn2⟩ := hc
    obtain ⟨y, rfl⟩ : t ∈ Set.range (Lattices.emb (N := SequenceAverages.N0 S) S.L S.k S.mT) := by
      rw [range_emb S.Lpos (SequenceAverages.N0_eq S)]
      exact T_zero_of_mem S ht
    have hLat : InLat S.L j y := (inLat_iff S.Lpos (SequenceAverages.N0_eq S) y).2 ht
    have hRow : (j, y, i) ∈ QB S := by
      simp only [QB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ, true_and]
      refine ⟨⟨Nat.lt_succ_of_le hjk, trivial⟩, hLat, ht, ?_, hn1, ?_⟩ <;> rw [bend_eq_step] <;> assumption
    have hCone := coneB_QB S hRM hn hD hWide hRow hj
    exact retained_pair_Bseq_local V V' (aC S • A) hn j i _ <|
      ConeB_mono (fun μ z hz => hV μ z (mem_nearD_of_mem hz.1)) _ _ _ hCone
  apply LinearMap.ext
  intro A
  apply LinearMap.ext
  intro B
  funext c
  change (((2 * c.ac : ℝ) : ℂ))⁻¹ • fderiv ℂ (fderiv ℂ (remMap S (fun _ => True) logM V c)) 0 A B =
    (((2 * c.ac : ℝ) : ℂ))⁻¹ • fderiv ℂ (fderiv ℂ (remMap S (fun _ => True) logM V' c)) 0 A B
  rw [hRem c]

end

end CoreLean.WalkLocal
