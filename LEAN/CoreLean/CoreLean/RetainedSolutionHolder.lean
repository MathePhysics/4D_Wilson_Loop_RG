module

public import CoreLean.RetainedRegularPairSetting
public import CoreLean.RetainedGlobalBounds
public import CoreLean.RetainedGlobalHolder
public import CoreLean.RetainedVectorSchauderComplete

@[expose] public section

/-! Weighted Hölder regularity for physical solutions on a Dirichlet domain. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds SmallFieldBlocks
  PairConcrete Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)

/-- The transport hypothesis on paths starting in either determining region. -/
def RetainedSolutionTransports (V : Cfg) : Prop :=
  ∀ (y : Bp S), let j := S.toDomSeq.sc y.1
    ∀ (x : Fine), (Blocks.dinf y.1 x < S.L^j ∨ x ∈ Blk S.toDomSeq j y.1) →
      ∀ γ : List (Bond (SequenceAverages.N0 S)), Transports.IsPath x γ → γ.length ≤ S.L^j →
      ∀ Z : Mat, ‖Ad (V.hol γ) Z‖ ≤ 2 * ‖Z‖

def retainedSolutionCurvatureConstant (L N : ℕ) : ℝ :=
  (1 / 8 : ℝ) * (L : ℝ)^4 * (512 * (N : ℝ) + 252 * (N : ℝ) * Real.sqrt N)

/-- The coefficient in the solution estimate, with the physical
curvature and Hessian constants. -/
def retainedSolutionHolderConstant (L N : ℕ) (δ β qQ Bg : ℝ) : ℝ :=
  let EL := (L : ℝ)^10 * Real.exp (δ * (L : ℝ)^4)
  EL * (L : ℝ)^4 * (3 + InteriorSchauder.CI β) *
    (2 + retainedSolutionCurvatureConstant L N + qQ + 8 * EL * Bg + 6 * L)

/-- The physical solution estimate for the compressed vector precision,
with the four backward sources formed on the entire fine lattice. -/
def RetainedSolutionHolderTheorem {G : GaugeGroup N} (hG : G.LieInput) : Prop :=
  ∀ (ΩD : Set Torus) (U V : Cfg) (δ β₀ β ε B₀ Bβ B'₀ B'β qQ σ : ℝ)
    (w : Bp S → ℝ), 0 < δ → 0 < β → β < 1 → 1 ≤ qQ → -3 ≤ σ → σ ≤ 3 →
    0 ≤ B₀ → S.IsWide ΩD →
    max (4 * (S.L : ℝ)^2) (max (S.toContSeq.r1 (1 / 2) (δ / 2))
      (32 * Real.log S.L / δ)) ≤ RM → 16 ≤ ellT S.L S.mT →
    landauWeightOfRate (δ / 8) w →
    PhysicalPropagatorBounds hG ΩD U V δ β₀ ε B₀ Bβ B'₀ B'β →
    (∀ i x, V i x ∈ G.complexified) →
    RetainedPairSmallCubeGauges G V (retainedVectorSchauderGaugeCutoff N) →
    RetainedSolutionTransports V →
    (∀ f : Forms,
      landauValueNorm w (σ - 1) (constraintOp S (fun _ => True) logM V 1 f) ≤
        qQ * landauValueNorm w (σ + 1) f) →
  ∀ (v p : Forms) (J : Fin 4 → Forms),
    (∀ μ x, v μ x ∈ G.lieC) →
    let D := S.ef ⁻¹' ΩD
    (∀ μ x, x ∉ bondsOf D μ → v μ x = 0) →
    (∀ μ x, x ∈ bondsOf D μ →
      DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) v μ x =
        physicalVectorDivergence false (aC S) V J μ x + p μ x) →
    let grad := fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (v i.2)
    landauLocalHolderNorm V w β σ grad ≤
      retainedSolutionHolderConstant S.L N δ β qQ (retainedGlobalBoundConstant S δ B₀) *
        (landauValueNorm w (σ + 1) v + landauValueNorm w σ grad +
          (∑ κ, landauLocalHolderNorm V w β σ (J κ)) + landauValueNorm w (σ - 1) p)

/-- The lower-order terms in the component equation before cutting them
off to the equation cube. -/
def retainedSolutionRemainder {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (V : Cfg) (v p : Forms) : Forms :=
  fun μ x => p μ x + vectorDirichletDP hG S V D v μ x -
    (Kop (aC S) V v μ x + hessOp' (aC S) hG V v μ x +
      constraintOp S (fun _ => True) logM V 1 v μ x)

/-- The component equation holds on every retained bond and uses the
untruncated physical backward differences of the sources. -/
theorem retained_solution_component_equation {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified)
    (v p : Forms) (J : Fin 4 → Forms)
    (hv : ∀ μ x, v μ x ∈ G.lieC) (hvD : ∀ μ x, x ∉ bondsOf D μ → v μ x = 0)
    (hEq : ∀ μ x, x ∈ bondsOf D μ →
      DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) v μ x =
        physicalVectorDivergence false (aC S) V J μ x + p μ x)
    (μ : Fin 4) (x : Fine) (hx : x ∈ bondsOf D μ) :
    Lap (aC S) V (v μ) x =
      (∑ κ, Dbw (aC S) V κ (J κ μ) x) + retainedSolutionRemainder hG D V v p μ x := by
  classical
  have hvP : piF1 hG D v = v := by
    funext i z
    change (bondsOf D i).indicator (fun z => piProj hG (v i z)) z = v i z
    by_cases hz : z ∈ bondsOf D i
    · rw [Set.indicator_of_mem hz, RelativeAverage.piProj_self hG (hv i z)]
    · rw [Set.indicator_of_notMem hz, hvD i z hz]
  have hOp := congrFun (congrFun (As_sub_Delta_retained hG S V hV D hvP) μ) x
  change Asop S hG V v μ x - DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) v μ x =
    vectorDirichletDP hG S V D v μ x at hOp
  rw [Asop_eq_laplacian_add_curvature, hEq μ x hx] at hOp
  rw [physicalVectorDivergence_apply] at hOp
  change Lap (aC S) V (v μ) x + Kop (aC S) V v μ x + hessOp' (aC S) hG V v μ x +
      constraintOp S (fun _ => True) logM V 1 v μ x -
        ((∑ κ, Dbw (aC S) V κ (J κ μ) x) + p μ x) =
    vectorDirichletDP hG S V D v μ x at hOp
  unfold retainedSolutionRemainder
  rw [← hOp]
  abel

/-- The smaller chart in the interior argument, centered at the site
being tested. Its radius is four spacings at scale j minus two. -/
def solutionHolderCube (x : Fine) (K : ℕ) : Set Fine :=
  {z | Blocks.dinf z x ≤ 4 * K}

/-- The physical chart corresponding to the lifted small-cube gauge. -/
def RetainedSolutionLocalGauge (G : GaugeGroup N) (V : Cfg) (x : Fine) (K : ℕ) : Prop :=
  let Q := solutionHolderCube x K
  let a := (K : ℝ) * a0 S
  ∃ (u : Fine → Matˣ) (A : Forms),
    (∀ z, u z ∈ G.carrier) ∧
    (∀ i z, z ∈ Q → z + unit _ i ∈ Q →
      A i z ∈ G.lieC ∧ a * ‖A i z‖ ≤ retainedVectorSchauderGaugeCutoff N ∧
      (V.gauge u) i z = expU (Complex.I • ((a0 S : ℂ) • A i z))) ∧
    (∀ i j z, z ∈ Q → z + unit _ i ∈ Q → z + unit _ j ∈ Q →
      z + unit _ j + unit _ i ∈ Q →
      a^2 * ‖Dfw (aC S) RelativeAverage.oneC j (A i) z‖ ≤ retainedVectorSchauderGaugeCutoff N)

private theorem solution_holder_lift_bond (x z : Fine) {K : ℕ} (hK : 1 ≤ K)
    (hRoom : 16 * K ≤ SequenceAverages.N0 S) (hz : z ∈ solutionHolderCube x K) (i : Fin 4) :
    liftZ (SFBox.xbar x) (z + unit _ i) = liftZ (SFBox.xbar x) z + Blocks.DomSeq.ez i := by
  apply liftZ_add_unit
  intro ν
  have hVal := (Blocks.cd_le_dinf z x ν).trans hz
  change (z ν - x ν).valMinAbs.natAbs ≤ 4 * K at hVal
  have hAbs : ((z ν - x ν).valMinAbs.natAbs : ℤ) ≤ 4 * (K : ℤ) := by exact_mod_cast hVal
  rw [Int.natCast_natAbs] at hAbs
  simp only [SFBox.xbar, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hN : 16 * (K : ℤ) ≤ (SequenceAverages.N0 S : ℤ) := by exact_mod_cast hRoom
  exact ⟨by omega, by omega⟩

omit [NeZero N] in
/-- The weighted solution proof uses the same small gauge as (S5),
transported from the covering cube to the fine-torus chart. -/
theorem retained_solution_local_gauge {G : GaugeGroup N} {V : Cfg}
    (hG : G.LieInput)
    (hGauge : RetainedPairSmallCubeGauges G V (retainedVectorSchauderGaugeCutoff N))
    (hTorus : 16 ≤ ellT S.L S.mT) (y : Bp S) (x : Fine)
    (hy : 2 ≤ S.toDomSeq.sc y.1) (hx : Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1) :
    RetainedSolutionLocalGauge G V x (S.L ^ (S.toDomSeq.sc y.1 - 2)) := by
  classical
  unfold RetainedSolutionLocalGauge
  intro Q a
  let j := S.toDomSeq.sc y.1
  let K := S.L ^ (j - 2)
  let c := SFBox.xbar x
  have hK : 1 ≤ K := pow_pos S.Lpos _
  have hRoom : 16 * K ≤ SequenceAverages.N0 S :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.Lpos (Nat.sub_le j 2))).trans
      (schauder_torus_width hTorus y)
  have hc : Blocks.proj (N := SequenceAverages.N0 S) c = x := by
    funext μ
    simp [c, Blocks.proj, SFBox.xbar]
  obtain ⟨u, B, hu, hB, hdB⟩ := hGauge y hy c (by rw [hc, Blocks.dinf_comm]; exact hx)
  have hIn (z : Fine) (hz : z ∈ Q) : Blocks.supZ (liftZ c z) c ≤ 4 * K := by
    refine Finset.sup_le fun ν _ => ?_
    have h := schauder_lift_in_cube (show Blocks.dinf z x ≤ 4 * K from hz) ν
    have hAbs : |liftZ c z ν - c ν| ≤ ((4 * K : ℕ) : ℤ) := by
      change 2 * |liftZ c z ν - c ν| ≤ 2 * ((4 * K : ℕ) : ℤ) at h
      omega
    exact_mod_cast (show ((liftZ c z ν - c ν).natAbs : ℤ) ≤ ((4 * K : ℕ) : ℤ) by
      rwa [Int.natCast_natAbs])
  let g (z : Fine) := if z ∈ Q then u (liftZ c z) else 1
  let A (i : Fin 4) (z : Fine) := (aC S)⁻¹ • B i (liftZ c z)
  have hη : 0 < a0 S := a0_pos S
  have hNorm : ‖aC S‖ = a0 S := by
    change ‖(a0 S : ℂ)‖ = a0 S
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  have hStep (z : Fine) (hz : z ∈ Q) (i : Fin 4) :
      liftZ c (z + unit _ i) = liftZ c z + Blocks.DomSeq.ez i :=
    solution_holder_lift_bond x z hK hRoom hz i
  have hGMem (z : Fine) : g z ∈ G.carrier := by
    by_cases hz : z ∈ Q
    · simpa only [g, ite_eq_left hz] using hu _ (hIn z hz)
    · simpa only [g, ite_eq_right hz] using G.carrier.one_mem
  refine ⟨g, A, hGMem, ?_, ?_⟩
  · intro i z hz hz'
    have hz'' : Blocks.supZ (liftZ c z + Blocks.DomSeq.ez i) c ≤ 4 * K := by
      rw [← hStep z hz i]
      exact hIn _ hz'
    obtain ⟨hLie, hBond, hVal⟩ := hB i (liftZ c z) (hIn z hz) hz''
    refine ⟨(G.lieCSubmodule hG).smul_mem _ hLie, ?_, ?_⟩
    · have hVal' : (K : ℝ) * ‖B i (liftZ c z)‖ ≤ retainedVectorSchauderGaugeCutoff N := by
        simpa only [K, Nat.cast_pow] using hVal
      change (K : ℝ) * a0 S * ‖(aC S)⁻¹ • B i (liftZ c z)‖ ≤ _
      rw [norm_smul, norm_inv, hNorm, show
        (K : ℝ) * a0 S * ((a0 S)⁻¹ * ‖B i (liftZ c z)‖) =
          (K : ℝ) * ‖B i (liftZ c z)‖ by field_simp [hη.ne']]
      exact hVal'
    · simp only [A, g, Config.gauge, ite_eq_left hz, ite_eq_left hz', hStep z hz i,
        smul_smul, mul_inv_cancel₀ (aC_ne S), one_smul]
      rw [proj_liftZ c z] at hBond
      exact hBond
  · intro i k z hz hzi hzk hzik
    have hzi' := hIn _ hzi
    have hzk' := hIn _ hzk
    have hzik' := hIn _ hzik
    rw [hStep z hz i] at hzi'
    rw [hStep z hz k] at hzk'
    rw [hStep (z + unit _ k) hzk i, hStep z hz k] at hzik'
    have hh := hdB k i (liftZ c z) (hIn z hz) hzk' hzi' hzik'
    have hh' : ((K : ℝ)^2) * ‖B i (liftZ c z + Blocks.DomSeq.ez k) - B i (liftZ c z)‖ ≤
        retainedVectorSchauderGaugeCutoff N := by
      simpa only [K, Nat.cast_pow] using hh
    change ((K : ℝ) * a0 S)^2 * ‖Dfw (aC S) RelativeAverage.oneC k (A i) z‖ ≤ _
    simp only [Dfw, RelativeAverage.oneC, Ad_one, A, hStep z hz k, ← smul_sub,
      smul_smul, norm_smul, norm_mul, norm_inv, hNorm]
    refine (show ((K : ℝ) * a0 S)^2 * ((a0 S)⁻¹ * (a0 S)⁻¹ *
        ‖B i (liftZ c z + Blocks.DomSeq.ez k) - B i (liftZ c z)‖) =
      (K : ℝ)^2 * ‖B i (liftZ c z + Blocks.DomSeq.ez k) - B i (liftZ c z)‖ by
      field_simp [hη.ne']).le.trans hh'

/-- The inner part of the solution chart on which the component
equation is used by the localization. -/
def solutionHolderEquationCube (x : Fine) (K : ℕ) : Set Fine :=
  {z | 2 * Blocks.dinf z x ≤ 5 * K}

private theorem solution_holder_cast_in_equation_cube (x : Fine) {K : ℕ} {z : Blocks.Zp}
    (hz : InteriorSchauder.InQ (SFBox.xbar x) (5 * (K : ℤ)) z) :
    SFBox.castS z ∈ solutionHolderEquationCube x K := by
  have hz' : InteriorSchauder.InQ (SFBox.xbar x) (2 * ((5 * K / 2 : ℕ) : ℤ)) z := by
    intro i
    have hi := hz i
    have hNat : 2 * (z i - SFBox.xbar x i).natAbs ≤ 5 * K := by
      exact_mod_cast (show (2 : ℤ) * ((z i - SFBox.xbar x i).natAbs : ℤ) ≤ 5 * (K : ℤ) by
        rwa [Int.natCast_natAbs])
    have hDiv : (z i - SFBox.xbar x i).natAbs ≤ 5 * K / 2 := by omega
    have hCast : ((z i - SFBox.xbar x i).natAbs : ℤ) ≤ ((5 * K / 2 : ℕ) : ℤ) := by
      exact_mod_cast hDiv
    rw [Int.natCast_natAbs] at hCast
    exact mul_le_mul_of_nonneg_left hCast (by norm_num)
  have h := schauder_cast_in_cube x hz'
  change 2 * Blocks.dinf (SFBox.castS z) x ≤ 5 * K
  omega

omit [NeZero N] in
/-- Lift all four backward sources to the integer interior estimate on
a physical chart of radius four spacings. The remainder is extended by
zero outside the inner equation cube. -/
theorem retained_solution_interior_lift (V : Cfg) (A : Forms) (x : Fine)
    {K : ℕ} (hK : 1 ≤ K) (hRoom : 16 * K ≤ SequenceAverages.N0 S)
    {β T : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hT : 0 ≤ T)
    (Λ : Fin 4 → ℝ)
    (hA : ∀ i z, z ∈ solutionHolderCube x K → z + unit _ i ∈ solutionHolderCube x K →
      ((K : ℝ) * a0 S) * ‖A i z‖ ≤ 1 / 32 ∧
      V i z = expU (Complex.I • ((a0 S : ℂ) • A i z)))
    (hdA : ∀ i j z, z ∈ solutionHolderCube x K → z + unit _ i ∈ solutionHolderCube x K →
      z + unit _ j ∈ solutionHolderCube x K → z + unit _ j + unit _ i ∈ solutionHolderCube x K →
      ((K : ℝ) * a0 S)^2 * ‖Dfw (aC S) RelativeAverage.oneC j (A i) z‖ ≤ 1 / 32)
    (v ρ : Scalars) (J : Fin 4 → Scalars)
    (heq : ∀ z ∈ solutionHolderEquationCube x K,
      Lap (aC S) V v z = (∑ κ, Dbw (aC S) V κ (J κ) z) + ρ z)
    (hv : ∀ z ∈ solutionHolderCube x K, ‖v z‖ ≤ T * ((K : ℝ) * a0 S))
    (hdv : ∀ i z, z ∈ solutionHolderCube x K → z + unit _ i ∈ solutionHolderCube x K →
      ‖Dfw (aC S) V i v z‖ ≤ T)
    (hρ : ∀ z ∈ solutionHolderEquationCube x K, ‖ρ z‖ ≤ T / ((K : ℝ) * a0 S))
    (hJ : ∀ κ z, z ∈ solutionHolderCube x K → ‖J κ z‖ ≤ Λ κ)
    (hmod : ∀ κ (z z' : Fine) (γ : List (Bond (SequenceAverages.N0 S))),
      z ∈ solutionHolderCube x K → z' ∈ solutionHolderCube x K → Blocks.d1 z z' ≤ K →
      IsShortest z z' γ →
      ‖Ad (V.hol γ) (J κ z') - J κ z‖ ≤ Λ κ * ((Blocks.d1 z z' : ℝ) / K)^β)
    (x' : Fine) (γ : List (Bond (SequenceAverages.N0 S)))
    (hd : Blocks.d1 x x' ≤ K) (hγ : IsShortest x x' γ) (ν : Fin 4) :
    ‖Ad (V.hol γ) (Dfw (aC S) V ν v x') - Dfw (aC S) V ν v x‖ ≤
      InteriorSchauder.CI β * (T + ∑ κ, Λ κ) * ((Blocks.d1 x x' : ℝ) / K)^β := by
  classical
  let c := SFBox.xbar x
  let η := a0 S
  let A' := schauderLiftField A
  let v' : Blocks.Zp → Mat := v ∘ SFBox.castS
  let J' (κ : Fin 4) : Blocks.Zp → Mat := J κ ∘ SFBox.castS
  let ρ' (z : Blocks.Zp) : Mat :=
    if SFBox.castS z ∈ solutionHolderEquationCube x K then ρ (SFBox.castS z) else 0
  have hη : 0 < η := a0_pos S
  have hKReal : 0 < (K : ℝ) := by exact_mod_cast hK
  have hIn {z : Blocks.Zp} (hz : InteriorSchauder.InQ c (8 * (K : ℤ)) z) :
      SFBox.castS z ∈ solutionHolderCube x K := by
    apply schauder_cast_in_cube x
    convert hz using 1
    push_cast
    ring
  have hAdd (z : Blocks.Zp) (i : Fin 4) :
      SFBox.castS (n := SequenceAverages.N0 S) (z + e4 i) = SFBox.castS z + unit _ i :=
    SFBox.castS_add_e4 z i
  have hLink (i : Fin 4) (z : Blocks.Zp) (hz : InteriorSchauder.InQ c (8 * (K : ℤ)) z)
      (hz' : InteriorSchauder.InQ c (8 * (K : ℤ)) (z + e4 i)) :
      V i (SFBox.castS z) = InteriorSchauder.Uf η A' i z :=
    (hA i _ (hIn hz) (hAdd z i ▸ hIn hz')).2
  have hEquation (z : Blocks.Zp) (hz : InteriorSchauder.InQ c (5 * (K : ℤ)) z) :
      InteriorSchauder.covLap η A' v' z =
        (∑ κ, InteriorSchauder.Dbw η A' κ (J' κ) z) + ρ' z := by
    have hz₀ := hz.mono (by omega : (5 : ℤ) * K ≤ 8 * K)
    have hb (i : Fin 4) : V i (SFBox.castS (z - e4 i)) =
        InteriorSchauder.Uf η A' i (z - e4 i) := by
      apply hLink i (z - e4 i) ((hz.sub_e i).mono (by omega))
      rwa [sub_add_cancel]
    have hSum : (∑ κ, InteriorSchauder.Dbw η A' κ (J' κ) z) =
        ∑ κ, Dbw (aC S) V κ (J κ) (SFBox.castS z) :=
      Finset.sum_congr rfl fun κ _ => schauder_lift_Dbw η A V (J κ) κ z (hb κ)
    rw [schauder_lift_Lap η A V v z (fun i => hLink i z hz₀ ((hz.add_e i).mono (by omega))) hb, hSum]
    have h := solution_holder_cast_in_equation_cube x hz
    simpa only [ρ', ite_eq_left h] using heq _ h
  have hModulus (κ : Fin 4) (z z' : Blocks.Zp) (l : List (Fin 4))
      (hz : InteriorSchauder.InQ c (8 * (K : ℤ)) z) (hz' : InteriorSchauder.InQ c (8 * (K : ℤ)) z')
      (hLen : l1 (z' - z) ≤ K) (hl : InteriorSchauder.IsShortest z z' l) :
      ‖Ad (InteriorSchauder.pathT η A' (InteriorSchauder.sgnv z z') z l) (J' κ z') - J' κ z‖ ≤
        Λ κ * (η * l1 (z' - z) / (K * η))^β := by
    let path := schauderProjectPath (n := SequenceAverages.N0 S) (InteriorSchauder.sgnv z z') z l
    have hlK : l.length ≤ K := by exact_mod_cast ((InteriorSchauder.length_eq_l1 hl).trans_le hLen)
    have hPath : IsShortest (SFBox.castS z) (SFBox.castS z') path :=
      schauder_project_shortest hl (by omega)
    have hDist : Blocks.d1 (SFBox.castS (n := SequenceAverages.N0 S) z) (SFBox.castS z') =
        l.length := by
      simpa only [path, schauder_project_path_length] using hPath.2.2.symm
    have hh := hmod κ _ _ path (hIn hz) (hIn hz') (hDist.trans_le hlK) hPath
    rw [schauder_project_shortest_hol η A V hl hz hz' hLink, hDist,
      InteriorSchauder.length_eq_l1 hl] at hh
    rw [show η * l1 (z' - z) / ((K : ℝ) * η) =
      l1 (z' - z) / K by field_simp [hη.ne', hKReal.ne']]
    exact hh
  have H : InteriorSchauder.Hyp η K c A' v' J' ρ' T Λ β := by
    refine ⟨hη, hK, ?_, ?_, hEquation, ?_, ?_, ?_, ?_, hModulus⟩
    · intro i z hz hz'
      exact (hA i _ (hIn hz) (hAdd z i ▸ hIn hz')).1
    · intro i j z hz hzj hzi hzji
      have hFlat : dfw η j (A' i) z =
          Dfw (aC S) RelativeAverage.oneC j (A i) (SFBox.castS z) := by
        simp only [η, A', dfw, schauderLiftField, aC, Dfw, RelativeAverage.oneC, Ad_one,
          SFBox.castS_add_e4, ← Complex.ofReal_inv]
        rfl
      rw [hFlat]
      exact hdA i j _ (hIn hz) (hAdd z i ▸ hIn hzi) (hAdd z j ▸ hIn hzj)
        (by simpa only [hAdd] using hIn hzji)
    · intro z hz
      exact hv _ (hIn hz)
    · intro i z hz hz'
      rw [schauder_lift_Dfw η A V v i z (hLink i z hz hz')]
      exact hdv i _ (hIn hz) (hAdd z i ▸ hIn hz')
    · intro z _
      by_cases hz : SFBox.castS z ∈ solutionHolderEquationCube x K
      · simpa only [ρ', ite_eq_left hz] using hρ _ hz
      · simp only [ρ', ite_eq_right hz, norm_zero]
        exact div_nonneg hT (mul_nonneg hKReal.le hη.le)
    · intro κ z hz
      exact hJ κ _ (hIn hz)
  let z := liftZ c x
  let z' := liftZ c x'
  have hx₀ : Blocks.dinf x x ≤ K := by rw [dinf_self'' S x]; exact Nat.zero_le _
  have hx'₀ : Blocks.dinf x' x ≤ K := by rw [Blocks.dinf_comm]; exact (Blocks.dinf_le_d1 _ _).trans hd
  have hz : InteriorSchauder.InQ c (4 * (K : ℤ) - 2) z :=
    (schauder_lift_in_cube hx₀).mono (by omega)
  have hz' : InteriorSchauder.InQ c (4 * (K : ℤ) - 2) z' :=
    (schauder_lift_in_cube hx'₀).mono (by omega)
  obtain ⟨hInt, hProj⟩ := schauder_lift_shortest_in_cube hx₀ hd (by omega) hγ
  have hℓ : l1 (z' - z) = (Blocks.d1 x x' : ℝ) := by
    rw [← InteriorSchauder.length_eq_l1 hInt, List.length_map, hγ.2.2]
  have hh := InteriorSchauder.interior_schauder hβ hβ₁ H hz hz'
    (by rw [hℓ]; exact_mod_cast hd) hInt ν
  have hz₀ := hz.mono (by omega : (4 : ℤ) * K - 2 ≤ 8 * K)
  have hz'₀ := hz'.mono (by omega : (4 : ℤ) * K - 2 ≤ 8 * K)
  rw [← schauder_project_shortest_hol η A V hInt hz₀ hz'₀ hLink, hProj,
    schauder_lift_Dfw η A V v ν z (hLink ν z hz₀ ((hz.add_e ν).mono (by omega))),
    schauder_lift_Dfw η A V v ν z' (hLink ν z' hz'₀ ((hz'.add_e ν).mono (by omega))),
    schauder_cast_lift x x, schauder_cast_lift x x', hℓ] at hh
  rwa [show η * (Blocks.d1 x x' : ℝ) / (K * η) =
      (Blocks.d1 x x' : ℝ) / K by field_simp [hη.ne', hKReal.ne']] at hh

omit [NeZero N] in
private theorem solution_holder_gauge_transport (V : Cfg) (u : Fine → Matˣ)
    (hu : ∀ z, ((u z : Matˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (f : Scalars) {x x' : Fine} {γ : List (Bond (SequenceAverages.N0 S))}
    (hγ : IsShortest x x' γ) :
    ‖Ad ((V.gauge u).hol γ) (AdF0 u f x') - AdF0 u f x‖ =
      ‖Ad (V.hol γ) (f x') - f x‖ := by
  have he : LatticePaths.endpt x γ = x' := (endpt_eq_pend _ _).trans hγ.2.1
  have hh := RegularAverages.hol_gauge V u γ x (chain_of_isPath γ x hγ.1)
  rw [he] at hh
  simp only [AdF0, hh, Ad_gauge, ← Ad_sub]
  exact SupportCont.opNorm_Ad_unitary (hu x) _

/-- Apply the interior lift in the local gauge and transfer its estimate
back to the actual connection and its physical sources. -/
theorem retained_solution_interior_of_gauge {G : GaugeGroup N} (V : Cfg) (x : Fine)
    {K : ℕ} (hK : 1 ≤ K) (hRoom : 16 * K ≤ SequenceAverages.N0 S)
    (hGauge : RetainedSolutionLocalGauge G V x K)
    {β T : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hT : 0 ≤ T) (Λ : Fin 4 → ℝ)
    (v ρ : Scalars) (J : Fin 4 → Scalars)
    (heq : ∀ z ∈ solutionHolderEquationCube x K,
      Lap (aC S) V v z = (∑ κ, Dbw (aC S) V κ (J κ) z) + ρ z)
    (hv : ∀ z ∈ solutionHolderCube x K, ‖v z‖ ≤ T * ((K : ℝ) * a0 S))
    (hdv : ∀ i z, z ∈ solutionHolderCube x K → z + unit _ i ∈ solutionHolderCube x K →
      ‖Dfw (aC S) V i v z‖ ≤ T)
    (hρ : ∀ z ∈ solutionHolderEquationCube x K, ‖ρ z‖ ≤ T / ((K : ℝ) * a0 S))
    (hJ : ∀ κ z, z ∈ solutionHolderCube x K → ‖J κ z‖ ≤ Λ κ)
    (hmod : ∀ κ (z z' : Fine) (γ : List (Bond (SequenceAverages.N0 S))),
      z ∈ solutionHolderCube x K → z' ∈ solutionHolderCube x K → Blocks.d1 z z' ≤ K →
      IsShortest z z' γ →
      ‖Ad (V.hol γ) (J κ z') - J κ z‖ ≤ Λ κ * ((Blocks.d1 z z' : ℝ) / K)^β)
    (x' : Fine) (γ : List (Bond (SequenceAverages.N0 S)))
    (hd : Blocks.d1 x x' ≤ K) (hγ : IsShortest x x' γ) (ν : Fin 4) :
    ‖Ad (V.hol γ) (Dfw (aC S) V ν v x') - Dfw (aC S) V ν v x‖ ≤
      InteriorSchauder.CI β * (T + ∑ κ, Λ κ) * ((Blocks.d1 x x' : ℝ) / K)^β := by
  obtain ⟨u, A, hu, hA, hdA⟩ := hGauge
  have hUnit (z : Fine) := G.unitary _ (hu z)
  have hc : retainedVectorSchauderGaugeCutoff N ≤ 1 / 32 := min_le_left _ _
  have hEq (z : Fine) (hz : z ∈ solutionHolderEquationCube x K) :
      Lap (aC S) (V.gauge u) (AdF0 u v) z =
        (∑ κ, Dbw (aC S) (V.gauge u) κ (AdF0 u (J κ)) z) + AdF0 u ρ z := by
    rw [Lap_gauge]
    simp only [Dbw_gauge, AdF0]
    rw [heq z hz, Ad_add]
    congr 1
    exact Ad_sum Finset.univ (u z) _
  have hV (z : Fine) (hz : z ∈ solutionHolderCube x K) :
      ‖AdF0 u v z‖ ≤ T * ((K : ℝ) * a0 S) :=
    (SupportCont.opNorm_Ad_unitary (hUnit z) _).le.trans (hv z hz)
  have hDv (i : Fin 4) (z : Fine) (hz : z ∈ solutionHolderCube x K)
      (hz' : z + unit _ i ∈ solutionHolderCube x K) :
      ‖Dfw (aC S) (V.gauge u) i (AdF0 u v) z‖ ≤ T := by
    rw [Dfw_gauge, AdF0, SupportCont.opNorm_Ad_unitary (hUnit z)]
    exact hdv i z hz hz'
  have hR (z : Fine) (hz : z ∈ solutionHolderEquationCube x K) :
      ‖AdF0 u ρ z‖ ≤ T / ((K : ℝ) * a0 S) :=
    (SupportCont.opNorm_Ad_unitary (hUnit z) _).le.trans (hρ z hz)
  have hSource (κ : Fin 4) (z : Fine) (hz : z ∈ solutionHolderCube x K) :
      ‖AdF0 u (J κ) z‖ ≤ Λ κ :=
    (SupportCont.opNorm_Ad_unitary (hUnit z) _).le.trans (hJ κ z hz)
  have hMod (κ : Fin 4) (z z' : Fine) (path : List (Bond (SequenceAverages.N0 S)))
      (hz : z ∈ solutionHolderCube x K) (hz' : z' ∈ solutionHolderCube x K)
      (hlen : Blocks.d1 z z' ≤ K) (hp : IsShortest z z' path) :
      ‖Ad ((V.gauge u).hol path) (AdF0 u (J κ) z') - AdF0 u (J κ) z‖ ≤
        Λ κ * ((Blocks.d1 z z' : ℝ) / K)^β :=
    (solution_holder_gauge_transport V u hUnit (J κ) hp).le.trans
      (hmod κ z z' path hz hz' hlen hp)
  have hh := retained_solution_interior_lift (V.gauge u) A x hK hRoom hβ hβ₁ hT Λ
    (fun i z hz hz' => ⟨(hA i z hz hz').2.1.trans hc, (hA i z hz hz').2.2⟩)
    (fun i j z hz hzi hzj hzji => (hdA i j z hz hzi hzj hzji).trans hc)
    (AdF0 u v) (AdF0 u ρ) (fun κ => AdF0 u (J κ)) hEq hV hDv hR hSource hMod x' γ hd hγ ν
  rwa [Dfw_gauge, solution_holder_gauge_transport V u hUnit (Dfw (aC S) V ν v) hγ] at hh

/-- The smaller centered chart of a fine site is contained in the
larger cube of its determining site. -/
theorem retained_solution_chart_in_cube (y : Bp S) (x : Fine)
    (hy : 2 ≤ S.toDomSeq.sc y.1) (hx : Blocks.dinf y.1 x < S.L^S.toDomSeq.sc y.1) :
    solutionHolderCube x (S.L^(S.toDomSeq.sc y.1 - 2)) ⊆ schauderCube y 4 := by
  let j := S.toDomSeq.sc y.1
  let K := S.L^(j - 2)
  have hPow : S.L^j = S.L^2 * K := by
    dsimp only [K]
    rw [← pow_add, Nat.add_comm, Nat.sub_add_cancel hy]
  have hFour : 4 ≤ S.L^2 := (by decide : 4 ≤ 3^2).trans (Nat.pow_le_pow_left S.three_le_L 2)
  have hr : 4 * K ≤ S.L^j := hPow ▸ Nat.mul_le_mul_right K hFour
  intro z hz
  change Blocks.dinf z x ≤ 4 * K at hz
  change Blocks.dinf z y.1 ≤ 4 * S.L^j
  have hx' : Blocks.dinf x y.1 ≤ S.L^j := by rw [Blocks.dinf_comm]; exact hx.le
  have h := (Blocks.dinf_triangle z x y.1).trans (Nat.add_le_add (hz.trans hr) hx')
  omega

theorem retained_solution_weighted_sample {ι : Type} [Finite ι]
    (w : Bp S → ℝ) (σ : ℝ) (f : ι → Fine → Mat) (i : ι) (x : Fine) :
    landauSiteWeight w x * ‖f i x‖ ≤
      vectorBlockSpacing S x ^ σ * landauValueNorm w σ f := by
  let a := vectorBlockSpacing S x
  have ha := vectorBlockSpacing_pos S x
  have h := mul_le_mul_of_nonneg_left (landauValue_sample_le w σ f i x) (Real.rpow_nonneg ha.le σ)
  change a^σ * (landauSiteWeight w x * a^(-σ) * ‖f i x‖) ≤ _ at h
  have heq : a^σ * (landauSiteWeight w x * a^(-σ) * ‖f i x‖) =
      landauSiteWeight w x * ‖f i x‖ := by
    calc
      _ = (a^σ * a^(-σ)) * (landauSiteWeight w x * ‖f i x‖) := by ring
      _ = _ := by rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, one_mul]
  rwa [heq] at h

private theorem retained_solution_cube_compare
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : |σ| ≤ 4)
    (hRM : 4 * (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate (δ / 8) w)
    (y : Bp S) (x : Fine) (hx : x ∈ schauderCube y 4) :
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    w y ≤ Real.exp (δ * (S.L : ℝ)^4) * w p ∧
      (a0 S * aB S p)^σ ≤ (S.L : ℝ)^4 * (a0 S * aB S y)^σ := by
  intro p
  let j := S.toDomSeq.sc y.1
  let j' := S.toDomSeq.sc p.1
  have hx' : x ∈ schauderCube y (4 + S.L) :=
    hx.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  obtain ⟨hJ, hJ', hDist⟩ := retained_schauder_cube_geometry hRM y x hx'
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL : (1 : ℝ) ≤ S.L := by linarith
  have hL₂ : (0 : ℝ) ≤ (S.L : ℝ)^2 := sq_nonneg _
  have hJr : (j : ℝ) ≤ j' + 1 := by exact_mod_cast hJ
  have hJr' : (j' : ℝ) ≤ j + 1 := by exact_mod_cast hJ'
  have hDiff : |(j : ℝ) - j'| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have hPow : (S.L : ℝ)^(4 * |(j : ℝ) - j'|) ≤ (S.L : ℝ)^4 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num; linarith)
  have hScale : (a0 S * aB S p)^σ ≤ (S.L : ℝ)^4 * (a0 S * aB S y)^σ := by
    have hh := GlobalBounds.rpow_scale_le hL (a0_pos S) hσ j j'
    have hBase : 0 ≤ ((S.L : ℝ)^j * a0 S)^σ :=
      Real.rpow_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hL) j) (a0_pos S).le) σ
    have h₁ := hh.trans (mul_le_mul_of_nonneg_right hPow hBase)
    simpa only [aB, j, j', mul_comm (a0 S)] using h₁
  have hGeom : (4 * (S.L : ℝ) * (4 + 2 * S.L)) / 8 ≤ (S.L : ℝ)^4 := by
    have hN : 0 ≤ (S.L : ℝ) * ((S.L : ℝ) - 2) :=
      mul_nonneg (zero_le_one.trans hL) (by linarith)
    have h₁ : 2 * (S.L : ℝ) ≤ (S.L : ℝ)^2 := by nlinarith only [hN]
    have h₂ : 2 * (S.L : ℝ)^2 ≤ (S.L : ℝ)^4 := by
      have hThree : (2 : ℝ) ≤ (S.L : ℝ)^2 := by nlinarith
      have hh := mul_le_mul_of_nonneg_right hThree hL₂
      nlinarith only [hh]
    linarith
  have hExp : Real.exp (δ / 8 * dB S y p) ≤ Real.exp (δ * (S.L : ℝ)^4) := by
    apply Real.exp_le_exp.2
    have h' : dB S y p ≤ 8 * (S.L : ℝ)^4 := hDist.trans (by linarith only [hGeom])
    have hh := mul_le_mul_of_nonneg_left h' (div_nonneg hδ.le (by norm_num : (0 : ℝ) ≤ 8))
    linarith only [hh]
  have hW : w y ≤ Real.exp (δ * (S.L : ℝ)^4) * w p :=
    (hw.2 y p).trans (mul_le_mul_of_nonneg_right hExp (hw.1 p).le)
  exact ⟨hW, hScale⟩

private theorem retained_solution_cube_envelope
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : |σ| ≤ 4)
    (hRM : 4 * (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate (δ / 8) w)
    (y : Bp S) (x : Fine) (hx : x ∈ schauderCube y 4)
    {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hPoint : let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
      w p * T ≤ (a0 S * aB S p)^σ * M) :
    w y * T ≤ retainedHolderNeighbourConstant S δ * (a0 S * aB S y)^σ * M := by
  let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  obtain ⟨hW, hScale⟩ := retained_solution_cube_compare hδ hσ hRM w hw y x hx
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  calc
    _ ≤ (Real.exp (δ * (S.L : ℝ)^4) * w p) * T :=
      mul_le_mul_of_nonneg_right hW hT
    _ = Real.exp (δ * (S.L : ℝ)^4) * (w p * T) := by ring
    _ ≤ Real.exp (δ * (S.L : ℝ)^4) * (((S.L : ℝ)^4 * (a0 S * aB S y)^σ) *
        M) := mul_le_mul_of_nonneg_left
      (hPoint.trans (mul_le_mul_of_nonneg_right hScale hM)) (Real.exp_pos _).le
    _ = ((S.L : ℝ)^4 * Real.exp (δ * (S.L : ℝ)^4)) *
        (a0 S * aB S y)^σ * M := by ring
    _ ≤ _ := by
      have hPow' : (S.L : ℝ)^4 ≤ (S.L : ℝ)^10 := pow_le_pow_right₀ hL (by decide)
      unfold retainedHolderNeighbourConstant
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hPow' (Real.exp_pos _).le)
        (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _)) hM

/-- Weight and spacing comparison on the larger determining cube,
using the same coefficient as the manuscript's weighted estimate. -/
theorem retained_solution_cube_norm {ι : Type} [Finite ι]
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : |σ| ≤ 4)
    (hRM : 4 * (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate (δ / 8) w)
    (f : ι → Fine → Mat) (y : Bp S) (i : ι) (x : Fine) (hx : x ∈ schauderCube y 4) :
    w y * ‖f i x‖ ≤ retainedHolderNeighbourConstant S δ * (a0 S * aB S y)^σ *
      landauValueNorm w σ f := by
  let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hPoint := retained_solution_weighted_sample w σ f i x
  have hSpacing : vectorBlockSpacing S x = a0 S * aB S p := by
    unfold vectorBlockSpacing aB
    rw [sc_bc]
  change w p * ‖f i x‖ ≤ vectorBlockSpacing S x ^ σ * landauValueNorm w σ f at hPoint
  rw [hSpacing] at hPoint
  have hNorm : 0 ≤ landauValueNorm w σ f :=
    (mul_nonneg (mul_nonneg (hw.1 p).le
      (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)) (norm_nonneg _)).trans
      (landauValue_sample_le w σ f i x)
  exact retained_solution_cube_envelope hδ hσ hRM w hw y x hx (norm_nonneg _) hNorm hPoint

/-- The backward divergence costs eight times the weighted forward
gradient after comparing the neighbouring determining blocks. -/
theorem retained_solution_divergence_bound {δ σ : ℝ} (hδ : 0 < δ) (hσ : |σ| ≤ 4)
    (hRM : 4 * (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate (δ / 8) w)
    (V : Cfg) (hTrans : RetainedSolutionTransports V) (v : Forms) :
    let grad := fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (v i.2)
    RetainedWeightedValueBound w σ (fun (_ : Unit) => Ds1L (aC S) V v)
      (8 * retainedHolderNeighbourConstant S δ * landauValueNorm w σ grad) := by
  intro grad y _ x hx
  let j := S.toDomSeq.sc y.1
  let K := S.L^j
  have hK : 1 ≤ K := pow_pos S.Lpos _
  have hNear : Blocks.dinf x y.1 < K := by exact_mod_cast dinf_lt_of_blk S hx
  have hOne (κ : Fin 4) : w y * ‖Dbw (aC S) V κ (v κ) x‖ ≤
      2 * (retainedHolderNeighbourConstant S δ * (a0 S * aB S y)^σ * landauValueNorm w σ grad) := by
    let b : Bond (SequenceAverages.N0 S) := ⟨x, κ, false⟩
    have hPath : Transports.IsPath x [b] := by simp [Transports.IsPath, b]
    have hn := hTrans y x (Or.inr hx) [b] hPath (by simpa only [List.length_singleton] using hK)
      (grad (κ, κ) (x - unit _ κ))
    have hHol : V.hol [b] = V.val b := by simp [Config.hol]
    rw [hHol] at hn
    have hInside : x - unit _ κ ∈ schauderCube y 4 := by
      change Blocks.dinf (x - unit _ κ) y.1 ≤ 4 * K
      have ht := Blocks.dinf_triangle (x - unit _ κ) x y.1
      have hs := dinf_sub_unit x κ
      omega
    have hh := retained_solution_cube_norm hδ hσ hRM w hw grad y (κ, κ) (x - unit _ κ) hInside
    rw [Dbw_eq_neg_Ad_Dfw, norm_neg]
    calc
      _ ≤ w y * (2 * ‖grad (κ, κ) (x - unit _ κ)‖) :=
        mul_le_mul_of_nonneg_left hn (hw.1 y).le
      _ = 2 * (w y * ‖grad (κ, κ) (x - unit _ κ)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (by norm_num)
  rw [Ds1L_apply]
  change w y * ‖∑ κ, Dbw (aC S) V κ (v κ) x‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw.1 y).le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun κ _ => hOne κ).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem retained_solution_norm_of_weighted {ι : Type} [Nonempty ι] (w : Bp S → ℝ)
    (σ : ℝ) (f : ι → Fine → Mat) {M : ℝ} (h : RetainedWeightedValueBound w σ f M) :
    landauValueNorm w σ f ≤ M := by
  apply landauValueNorm_le
  intro i x
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let a := vectorBlockSpacing S x
  have ha := vectorBlockSpacing_pos S x
  have hv := h y i x (mem_blk_bc S x)
  have hSpacing : a0 S * aB S y = a := by
    unfold a vectorBlockSpacing aB
    rw [sc_bc]
  change w y * ‖f i x‖ ≤ (a0 S * aB S y)^σ * M at hv
  rw [hSpacing] at hv
  change w y * a^(-σ) * ‖f i x‖ ≤ M
  calc
    _ = a^(-σ) * (w y * ‖f i x‖) := by ring
    _ ≤ a^(-σ) * (a^σ * M) := mul_le_mul_of_nonneg_left hv (Real.rpow_nonneg ha.le _)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]

/-- The retained scalar projection controls the longitudinal term of
the physical vector equation in the weighted value norm. -/
theorem retained_solution_projection_bound {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set Torus) (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified)
    {δ σ Bg : ℝ} (hδ : 0 < δ) (hσ : |σ| ≤ 4)
    (hRM : 4 * (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate (δ / 8) w)
    (hTrans : RetainedSolutionTransports V) (v : Forms) (hv : ∀ μ x, v μ x ∈ G.lieC)
    (hGreen : RetainedGlobalGreenClaims hG ΩD V δ Bg) :
    let grad := fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (v i.2)
    landauValueNorm w (σ - 1) (vectorDirichletDP hG S V (S.ef ⁻¹' ΩD) v) ≤
      Bg * (8 * retainedHolderNeighbourConstant S δ * landauValueNorm w σ grad) := by
  intro grad
  have hN : 0 ≤ landauValueNorm w σ grad :=
    (mul_nonneg (mul_nonneg (hw.1 _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _))
      (norm_nonneg _)).trans (landauValue_sample_le w σ grad (0, 0) 0)
  have hBound := retained_solution_divergence_bound hδ hσ hRM w hw V hTrans v
  have hLie (x : Fine) : Ds1L (aC S) V v x ∈ G.lieC := by
    rw [Ds1L_apply]
    change (∑ i, Dbw (aC S) V i (v i) x) ∈ G.lieC
    let M := G.lieCSubmodule hG
    refine M.sum_mem fun i _ => ?_
    exact M.smul_mem _ (M.sub_mem
      (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem (hV i _)) (hv i _)) (hv i x))
  have hGlobal := (hGreen.scalar w hw σ hσ (Ds1L (aC S) V v)
    (8 * retainedHolderNeighbourConstant S δ * landauValueNorm w σ grad)
    (mul_nonneg (by unfold retainedHolderNeighbourConstant; positivity) hN) hLie hBound).2.2.2.2
  exact retained_solution_norm_of_weighted w (σ - 1) _ hGlobal

/-- Compare source values and transported differences with the weighted
local source norm. A pair used by the smaller chart fits in the enlarged
determining block of its first endpoint. -/
theorem retained_solution_source_cube_bounds {ι : Type} [Finite ι]
    {δ σ β : ℝ} (hδ : 0 < δ) (hσ : |σ| ≤ 4) (hβ : 0 ≤ β)
    (hRM : 4 * (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate (δ / 8) w)
    (V : Cfg) (f : ι → Fine → Mat) (y : Bp S) (hy : 2 ≤ S.toDomSeq.sc y.1)
    (z : Fine) (hz : z ∈ schauderCube y 4) :
    let K := S.L^(S.toDomSeq.sc y.1 - 2)
    let M := retainedHolderNeighbourConstant S δ * (a0 S * aB S y)^σ *
      landauLocalHolderNorm V w β σ f
    (∀ i, w y * ‖f i z‖ ≤ M) ∧
    ∀ i (z' : Fine) (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.d1 z z' ≤ K → IsShortest z z' γ →
      w y * ‖Ad (V.hol γ) (f i z') - f i z‖ ≤ M * ((Blocks.d1 z z' : ℝ) / K)^β := by
  intro K M
  let p : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  let j := S.toDomSeq.sc y.1
  let j' := S.toDomSeq.sc p.1
  let a := a0 S * aB S p
  have hp : z ∈ Blk S.toDomSeq j' p.1 := mem_blk_bc S z
  have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S p)
  have hL : 0 < S.L := S.Lpos
  have hK : 0 < K := pow_pos hL _
  have hz' : z ∈ schauderCube y (4 + S.L) :=
    hz.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hJ : j ≤ j' + 1 := (retained_schauder_cube_geometry hRM y z hz').1
  have hPower : S.L * K ≤ S.L^j' := by
    change S.L * S.L^(j - 2) ≤ _
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hL (by omega)
  have hShort : 2 * K < S.L^j' :=
    (Nat.mul_lt_mul_of_pos_right (by have := S.three_le_L; omega : 2 < S.L) hK).trans_le hPower
  obtain ⟨A, H, hA, hH, hTotal, hValue, hHolder⟩ := local_box_envelopes V w hw.1 β σ f p
  let W := landauLocalHolderNorm V w β σ f
  have hW : 0 ≤ W := by
    apply nonneg_of_mul_nonneg_right _ (Real.rpow_pos_of_pos ha σ)
    exact (mul_nonneg (hw.1 p).le (add_nonneg hA hH)).trans hTotal
  have hAH : w y * (A + H) ≤ M :=
    retained_solution_cube_envelope hδ hσ hRM w hw y z hz (add_nonneg hA hH) hW hTotal
  have hM : 0 ≤ M := (mul_nonneg (hw.1 y).le (add_nonneg hA hH)).trans hAH
  have hHalf : Blocks.dinf z p.1 ≤ Blocks.half S.L j' := dinf_le_half S hp
  have hOdd := Blocks.two_half_add_one S.L_odd j'
  have hZ : Blocks.dinf z p.1 < S.L^j' := by omega
  refine ⟨fun i => (mul_le_mul_of_nonneg_left
    ((hValue i z hZ).trans (le_add_of_nonneg_right hH)) (hw.1 y).le).trans hAH, ?_⟩
  intro i z' γ hlen hγ
  have hD : Blocks.dinf z' p.1 < S.L^j' := by
    have hh := Blocks.dinf_triangle z' z p.1
    have hq : Blocks.dinf z' z ≤ K := by
      rw [Blocks.dinf_comm]
      exact (Blocks.dinf_le_d1 _ _).trans hlen
    omega
  by_cases heq : z = z'
  · subst z'
    have hNil : γ = [] := List.length_eq_zero_iff.mp (hγ.2.2.trans (d1_self z))
    simp only [hNil, Config.hol, List.map_nil, List.prod_nil, Ad_one, sub_self, norm_zero, mul_zero]
    exact mul_nonneg hM (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
  · have hLen' : Blocks.d1 z z' ≤ S.L^j' := hlen.trans (by omega)
    have hDiff := hHolder i z z' γ hZ hD heq hLen' hγ
    have hDen : (K : ℝ) ≤ aB S p := by
      have hh : K ≤ S.L^j' := by omega
      unfold aB
      exact_mod_cast hh
    have hβScale : ((Blocks.d1 z z' : ℝ) / aB S p)^β ≤ ((Blocks.d1 z z' : ℝ) / K)^β :=
      Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (aB_pos S p).le)
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hK) hDen) hβ
    have hNorm := hDiff.trans (mul_le_mul_of_nonneg_right hβScale hH)
    calc
      _ ≤ w y * (((Blocks.d1 z z' : ℝ) / K)^β * H) :=
        mul_le_mul_of_nonneg_left hNorm (hw.1 y).le
      _ = (w y * H) * ((Blocks.d1 z z' : ℝ) / K)^β := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (hw.1 y).le).trans hAH)
        (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)

private theorem retained_solution_chart_curvature {G : GaugeGroup N} (hG : G.LieInput)
    (hGroup : G.carrier ≤ G.complexified) (V : Cfg) (v : Forms)
    (center : Fine) {K : ℕ} (hK : 1 ≤ K) (hGauge : RetainedSolutionLocalGauge G V center K)
    {M : ℝ} (hM : 0 ≤ M) (hVal : ∀ μ z, z ∈ solutionHolderCube center K → ‖v μ z‖ ≤ M)
    (μ : Fin 4) (z : Fine) (hz : z ∈ solutionHolderEquationCube center K) :
    ‖Kop (aC S) V v μ z‖ + ‖hessOp' (aC S) hG V v μ z‖ ≤
      (1 / 8 : ℝ) * (512 * (N : ℝ) + 252 * (N : ℝ) * Real.sqrt N) *
        M / ((K : ℝ) * a0 S)^2 := by
  obtain ⟨u, A, hu, hA, hdA⟩ := hGauge
  let b := (K : ℝ) * a0 S
  have hb : 0 < b := mul_pos (by exact_mod_cast hK) (a0_pos S)
  have hUnit (z : Fine) := G.unitary _ (hu z)
  have hv (i : Fin 4) (x : Fine) (hx : x ∈ schauderCubeAt center K) :
      ‖AdF1 u v i x‖ ≤ M / b * b := by
    rw [div_mul_cancel₀ _ hb.ne']
    exact (SupportCont.opNorm_Ad_unitary (hUnit x) _).le.trans (hVal i x hx)
  obtain ⟨hk, hh⟩ := retained_vector_schauder_curvature_at hG (V.gauge u) A (AdF1 u v)
    center hK (fun i x hx hx' => (hA i x hx hx').2) hdA (T := M / b) hv μ z hz
  rw [schauder_Kop_gauge (S := S) V u v, AdF1, SupportCont.opNorm_Ad_unitary (hUnit z)] at hk
  have hEq := SFCov.hessOp'_gauge (aC S) hG (aC_ne S) v V u (fun x => hGroup (hu x))
  rw [hEq, AdF1, SupportCont.opNorm_Ad_unitary (hUnit z)] at hh
  let c := retainedVectorSchauderGaugeCutoff N
  let D := 252 * ((N : ℝ) * Real.sqrt N)
  have hc : 3 * c ≤ 1 / 8 := by
    have h := min_le_left (1 / 32 : ℝ) ((1 / 3) * (1 / (48 * Real.sqrt N)))
    change c ≤ 1 / 32 at h
    linarith
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hCoeff : 60 * (3 * c) + D * (3 * c) ≤ (1 / 8 : ℝ) * (512 * (N : ℝ) + D) := by
    have hDc := mul_le_mul_of_nonneg_left hc hD
    linarith only [hc, hN, hDc]
  refine (add_le_add hk hh).trans ?_
  change 60 * (3 * c) * (M / b) / b + D * (3 * c) * (M / b) / b ≤ _
  have he := mul_le_mul_of_nonneg_right hCoeff (div_nonneg hM (sq_nonneg b))
  calc
    _ = (60 * (3 * c) + D * (3 * c)) * (M / b^2) := by field_simp [hb.ne']
    _ ≤ 1 / 8 * (512 * (N : ℝ) + D) * (M / b^2) := he
    _ = _ := by dsimp only [b, D]; ring

private theorem solution_holder_spacing (y : Bp S) (hy : 2 ≤ S.toDomSeq.sc y.1) :
    a0 S * aB S y =
      (S.L : ℝ)^2 * (((S.L^(S.toDomSeq.sc y.1 - 2) : ℕ) : ℝ) * a0 S) := by
  unfold aB
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_comm, Nat.sub_add_cancel hy]
  ring

theorem solution_holder_norm_nonneg {ι : Type} [Finite ι] [Nonempty ι]
    (w : Bp S → ℝ) (hw : ∀ y, 0 ≤ w y) (σ : ℝ) (f : ι → Fine → Mat) :
    0 ≤ landauValueNorm w σ f := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (mul_nonneg (mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _))
    (norm_nonneg (f i 0))).trans (landauValue_sample_le w σ f i 0)

/-- Quantitative component remainder on the inner equation cube, with
the averaging and scalar-projection bounds at the actual weight. -/
theorem retained_solution_remainder_cube {G : GaugeGroup N} (hG : G.LieInput)
    (hGroup : G.carrier ≤ G.complexified) (V : Cfg) (v p : Forms)
    {δ σ : ℝ} (hδ : 0 < δ) (hσ : -3 ≤ σ) (hσ' : σ ≤ 3)
    (hRM : 4 * (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate (δ / 8) w)
    (D : Set Fine) {P Q : ℝ}
    (hP : landauValueNorm w (σ - 1) (vectorDirichletDP hG S V D v) ≤ P)
    (hQ : landauValueNorm w (σ - 1) (constraintOp S (fun _ => True) logM V 1 v) ≤ Q)
    (y : Bp S) (center : Fine) (hy : 2 ≤ S.toDomSeq.sc y.1)
    (hcenter : Blocks.dinf y.1 center < S.L^(S.toDomSeq.sc y.1))
    (hGauge : RetainedSolutionLocalGauge G V center (S.L^(S.toDomSeq.sc y.1 - 2)))
    (μ : Fin 4) (z : Fine) (hz : z ∈ solutionHolderEquationCube center (S.L^(S.toDomSeq.sc y.1 - 2))) :
    w y * ‖retainedSolutionRemainder hG D V v p μ z‖ ≤
      retainedHolderNeighbourConstant S δ * (a0 S * aB S y)^(σ - 1) *
        (landauValueNorm w (σ - 1) p +
          retainedSolutionCurvatureConstant S.L N * landauValueNorm w (σ + 1) v + P + Q) := by
  let K := S.L^(S.toDomSeq.sc y.1 - 2)
  let b := (K : ℝ) * a0 S
  let a := a0 S * aB S y
  let EL := retainedHolderNeighbourConstant S δ
  let Nv := landauValueNorm w (σ + 1) v
  let M := EL * a^(σ + 1) * Nv
  have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
  have hK : 1 ≤ K := pow_pos S.Lpos _
  have hb : 0 < b := mul_pos (by exact_mod_cast hK) (a0_pos S)
  have hNv : 0 ≤ Nv := solution_holder_norm_nonneg w (fun p => (hw.1 p).le) _ v
  have hM : 0 ≤ M := by dsimp only [M, EL, retainedHolderNeighbourConstant]; positivity
  have hMinus : |σ - 1| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have hPlus : |σ + 1| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have hzInner : z ∈ solutionHolderCube center K := by
    change 2 * Blocks.dinf z center ≤ 5 * K at hz
    change Blocks.dinf z center ≤ 4 * K
    omega
  have hzOuter := retained_solution_chart_in_cube y center hy hcenter hzInner
  have hv' (i : Fin 4) (x : Fine) (hx : x ∈ solutionHolderCube center K) : ‖v i x‖ ≤ M / w y := by
    apply (le_div_iff₀ (hw.1 y)).2
    rw [mul_comm]
    exact retained_solution_cube_norm hδ hPlus hRM w hw v y i x
      (retained_solution_chart_in_cube y center hy hcenter hx)
  have hCurv := retained_solution_chart_curvature hG hGroup V v center hK hGauge
    (div_nonneg hM (hw.1 y).le) hv' μ z hz
  have hRpow : a^(σ + 1) / b^2 = (S.L : ℝ)^4 * a^(σ - 1) := by
    have hScale : a = (S.L : ℝ)^2 * b := solution_holder_spacing y hy
    have hScale₂ : (S.L : ℝ)^4 * b^2 = a^2 := by rw [hScale]; ring
    apply (div_eq_iff (pow_ne_zero 2 hb.ne')).2
    rw [show (S.L : ℝ)^4 * a^(σ - 1) * b^2 = a^(σ - 1) * ((S.L : ℝ)^4 * b^2) by ring,
      hScale₂, ← Real.rpow_natCast, ← Real.rpow_add ha]
    norm_num
    congr 1
    ring
  have hKC : w y * (‖Kop (aC S) V v μ z‖ + ‖hessOp' (aC S) hG V v μ z‖) ≤
      EL * a^(σ - 1) * (retainedSolutionCurvatureConstant S.L N * Nv) := by
    refine (mul_le_mul_of_nonneg_left hCurv (hw.1 y).le).trans_eq ?_
    calc
      _ = (1 / 8 : ℝ) * (512 * (N : ℝ) + 252 * (N : ℝ) * Real.sqrt N) * M / b^2 := by
        change w y * ((1 / 8 : ℝ) * (512 * (N : ℝ) + 252 * (N : ℝ) * Real.sqrt N) *
          (M / w y) / b^2) = _
        field_simp [(hw.1 y).ne', hb.ne']
      _ = (1 / 8 : ℝ) * (512 * (N : ℝ) + 252 * (N : ℝ) * Real.sqrt N) *
          EL * (a^(σ + 1) / b^2) * Nv := by dsimp only [M]; ring
      _ = _ := by rw [hRpow]; unfold retainedSolutionCurvatureConstant; ring
  have hPositive : 0 ≤ EL * a^(σ - 1) :=
    mul_nonneg (by unfold EL retainedHolderNeighbourConstant; positivity) (Real.rpow_nonneg ha.le _)
  have hP' := (retained_solution_cube_norm hδ hMinus hRM w hw
    (vectorDirichletDP hG S V D v) y μ z hzOuter).trans
    (mul_le_mul_of_nonneg_left hP hPositive)
  have hQ' := (retained_solution_cube_norm hδ hMinus hRM w hw
    (constraintOp S (fun _ => True) logM V 1 v) y μ z hzOuter).trans
    (mul_le_mul_of_nonneg_left hQ hPositive)
  have hp := retained_solution_cube_norm hδ hMinus hRM w hw p y μ z hzOuter
  let R := vectorDirichletDP hG S V D v μ z
  let K₀ := Kop (aC S) V v μ z
  let H := hessOp' (aC S) hG V v μ z
  let Q₀ := constraintOp S (fun _ => True) logM V 1 v μ z
  have hr : ‖retainedSolutionRemainder hG D V v p μ z‖ ≤
      ‖p μ z‖ + ‖R‖ + (‖K₀‖ + ‖H‖) + ‖Q₀‖ := by
    change ‖p μ z + R - (K₀ + H + Q₀)‖ ≤ _
    linarith only [norm_sub_le (p μ z + R) (K₀ + H + Q₀), norm_add_le (p μ z) R,
      norm_add_le (K₀ + H) Q₀, norm_add_le K₀ H]
  refine (mul_le_mul_of_nonneg_left hr (hw.1 y).le).trans ?_
  simp only [mul_add, R, K₀, H, Q₀]
  linarith only [hp, hP', hQ', hKC]

/-- The equation cube and the second endpoint of each tested bond
are in the wide Dirichlet domain. -/
theorem retained_solution_equation_bond (ΩD : Set Torus) (hWide : S.IsWide ΩD)
    (hRM : 4 * (S.L : ℝ)^2 ≤ RM) (y : Bp S) (x : Fine)
    (hy : 2 ≤ S.toDomSeq.sc y.1) (hx : Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1)
    (z : Fine) (hz : z ∈ solutionHolderEquationCube x (S.L^(S.toDomSeq.sc y.1 - 2)))
    (μ : Fin 4) : z ∈ bondsOf (S.ef ⁻¹' ΩD) μ := by
  let j := S.toDomSeq.sc y.1
  let K := S.L^(j - 2)
  let Ky := S.L^j
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have h5 : 5 * (S.L : ℝ) ≤ RM := (by nlinarith : 5 * (S.L : ℝ) ≤ 4 * (S.L : ℝ)^2).trans hRM
  have hKy : 1 < Ky := by
    have hh : S.L ≤ S.L^j := by
      simpa only [pow_one] using Nat.pow_le_pow_right S.Lpos (show 1 ≤ j by omega)
    exact (show 1 < S.L from lt_of_lt_of_le (by decide) S.three_le_L).trans_le hh
  have hz' : z ∈ solutionHolderCube x K := by
    change 2 * Blocks.dinf z x ≤ 5 * K at hz
    change Blocks.dinf z x ≤ 4 * K
    omega
  have hz4 : Blocks.dinf z y.1 ≤ 4 * Ky := retained_solution_chart_in_cube y x hy hx hz'
  have hplus : Blocks.dinf (z + unit _ μ) y.1 ≤ 4 * Ky + 1 := by
    have hh := (Blocks.dinf_triangle (z + unit _ μ) z y.1).trans
      (Nat.add_le_add (dinf_add_unit z μ) hz4)
    omega
  have hD (t : Fine) (ht : Blocks.dinf t y.1 ≤ 4 * Ky + 1) : S.ef t ∈ ΩD := by
    have hNear : dist (S.ef t) (S.ef y.1) < 5 * sp S.L S.k j := by
      rw [dist_eq_norm, norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
      have hLt : Blocks.dinf t y.1 < 5 * Ky := by omega
      have hCast : (Blocks.dinf t y.1 : ℝ) < 5 * (S.L : ℝ)^j := by
        change Blocks.dinf t y.1 < 5 * S.L ^ j at hLt
        exact_mod_cast hLt
      have hh := mul_lt_mul_of_pos_right hCast (eta_pos (k := S.k) S.Lpos)
      simpa only [sp, mul_assoc, mul_comm (eta S.L S.k)] using hh
    have hLayer := S.layer_bonds_i h5 (S.toDomSeq.sc_le y.1) (S.ef_mem_sc y.1) hNear
    have hFirst := S.Ω_anti (by omega : 1 ≤ j - 1) hLayer
    rcases hWide with h | h
    · rw [h]
      trivial
    · exact h _ ⟨_, hFirst, by
        rw [dist_self]
        exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le⟩
  exact ⟨hD z (hz4.trans (Nat.le_add_right _ _)), hD _ hplus⟩

/-- Rescale the interior estimate on the smaller chart back to the
determining scale. -/
theorem retained_solution_near_on_tile {G : GaugeGroup N} (V : Cfg)
    (y : Bp S) (x : Fine) (hy : 2 ≤ S.toDomSeq.sc y.1) (hTorus : 16 ≤ ellT S.L S.mT)
    {β T : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) (hT : 0 ≤ T)
    (Λ : Fin 4 → ℝ) (hΛ : ∀ κ, 0 ≤ Λ κ) (v ρ : Scalars) (J : Fin 4 → Scalars) :
    let K := S.L^(S.toDomSeq.sc y.1 - 2)
    let a := a0 S * aB S y
    RetainedSolutionLocalGauge G V x K →
    (∀ z ∈ solutionHolderEquationCube x K,
      Lap (aC S) V v z = (∑ κ, Dbw (aC S) V κ (J κ) z) + ρ z) →
    (∀ z ∈ solutionHolderCube x K, ‖v z‖ ≤ T * a) →
    (∀ i z, z ∈ solutionHolderCube x K → z + unit _ i ∈ solutionHolderCube x K →
      ‖Dfw (aC S) V i v z‖ ≤ T) →
    (∀ z ∈ solutionHolderEquationCube x K, ‖ρ z‖ ≤ T / a) →
    (∀ κ z, z ∈ solutionHolderCube x K → ‖J κ z‖ ≤ Λ κ) →
    (∀ κ (z z' : Fine) (γ : List (Bond (SequenceAverages.N0 S))),
      z ∈ solutionHolderCube x K → z' ∈ solutionHolderCube x K → Blocks.d1 z z' ≤ K →
      IsShortest z z' γ →
      ‖Ad (V.hol γ) (J κ z') - J κ z‖ ≤ Λ κ * ((Blocks.d1 z z' : ℝ) / K)^β) →
    ∀ (x' : Fine) (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.d1 x x' ≤ K → IsShortest x x' γ → ∀ ν,
      ‖Ad (V.hol γ) (Dfw (aC S) V ν v x') - Dfw (aC S) V ν v x‖ ≤
        (S.L : ℝ)^4 * InteriorSchauder.CI β * (T + ∑ κ, Λ κ) *
          ((Blocks.d1 x x' : ℝ) / aB S y)^β := by
  intro K a hGauge heq hv hdv hρ hJ hmod x' γ hd hγ ν
  let b := (K : ℝ) * a0 S
  have hK : 1 ≤ K := pow_pos S.Lpos _
  have hKp : (0 : ℝ) < K := by exact_mod_cast hK
  have hb : 0 < b := mul_pos hKp (a0_pos S)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL₂ : (1 : ℝ) ≤ (S.L : ℝ)^2 := one_le_pow₀ hL
  have hRoom : 16 * K ≤ SequenceAverages.N0 S :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right S.Lpos (Nat.sub_le _ _))).trans
      (schauder_torus_width hTorus y)
  have ha : a = (S.L : ℝ)^2 * b := solution_holder_spacing y hy
  have hT' : 0 ≤ (S.L : ℝ)^2 * T := mul_nonneg (sq_nonneg _) hT
  have hv' (z : Fine) (hz : z ∈ solutionHolderCube x K) : ‖v z‖ ≤ (S.L : ℝ)^2 * T * b := by
    exact (hv z hz).trans_eq (by rw [ha]; ring)
  have hdv' (i : Fin 4) (z : Fine) (hz : z ∈ solutionHolderCube x K)
      (hz' : z + unit _ i ∈ solutionHolderCube x K) : ‖Dfw (aC S) V i v z‖ ≤ (S.L : ℝ)^2 * T :=
    (hdv i z hz hz').trans (le_mul_of_one_le_left hT hL₂)
  have hρ' (z : Fine) (hz : z ∈ solutionHolderEquationCube x K) :
      ‖ρ z‖ ≤ (S.L : ℝ)^2 * T / b := by
    have hab : b ≤ a := by rw [ha]; exact le_mul_of_one_le_left hb.le hL₂
    exact (hρ z hz).trans ((div_le_div_of_nonneg_left hT hb hab).trans
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left hT hL₂) hb.le))
  have hh := retained_solution_interior_of_gauge V x hK hRoom hGauge hβ hβ₁ hT' Λ v ρ J
    heq hv' hdv' hρ' hJ hmod x' γ hd hγ ν
  have hScale : (S.L : ℝ)^2 * K = aB S y := by
    change (S.L : ℝ)^2 * ((S.L^(S.toDomSeq.sc y.1 - 2) : ℕ) : ℝ) = aB S y
    unfold aB
    push_cast
    rw [← pow_add, Nat.add_comm, Nat.sub_add_cancel hy]
  have hRescale := InteriorSchauder.rescale hL (Nat.cast_nonneg (Blocks.d1 x x')) hKp hβ.le hβ₁.le
  rw [hScale] at hRescale
  have hSum : 0 ≤ ∑ κ, Λ κ := Finset.sum_nonneg fun κ _ => hΛ κ
  have hC := InteriorSchauder.CI_nonneg hβ hβ₁
  have hB : (S.L : ℝ)^2 * T + ∑ κ, Λ κ ≤ (S.L : ℝ)^2 * (T + ∑ κ, Λ κ) := by
    rw [mul_add]
    exact add_le_add_right (le_mul_of_one_le_left hSum hL₂) _
  refine hh.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hB hC) hRescale
    (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hKp.le) β)
    (mul_nonneg hC (mul_nonneg (sq_nonneg _) (add_nonneg hT hSum)))).trans_eq ?_)
  ring

theorem solution_holder_local_norm_nonneg {ι : Type} [Finite ι] (V : Cfg)
    (w : Bp S → ℝ) (hw : ∀ y, 0 < w y) (β σ : ℝ) (f : ι → Fine → Mat) (y : Bp S) :
    0 ≤ landauLocalHolderNorm V w β σ f := by
  obtain ⟨A, H, hA, hH, hTotal, _, _⟩ := local_box_envelopes V w hw β σ f y
  have ha : 0 < a0 S * aB S y := mul_pos (a0_pos S) (aB_pos S y)
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (hw y).le (add_nonneg hA hH)).trans hTotal) (Real.rpow_pos_of_pos ha σ)

/-- The near-pair bound on a positive determining scale, with the local
inputs supplied by the weighted physical solution and source norms. -/
theorem retained_solution_near_weighted {G : GaugeGroup N} (hG : G.LieInput)
    (hGroup : G.carrier ≤ G.complexified) (ΩD : Set Torus) (hWide : S.IsWide ΩD)
    (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified)
    (hGauge : RetainedPairSmallCubeGauges G V (retainedVectorSchauderGaugeCutoff N))
    {δ β σ : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hβ₁ : β < 1) (hσ : -3 ≤ σ) (hσ' : σ ≤ 3)
    (hRM : 4 * (S.L : ℝ)^2 ≤ RM) (hTor : 16 ≤ ellT S.L S.mT)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (δ / 8) w)
    (v p : Forms) (J : Fin 4 → Forms) (hv : ∀ i x, v i x ∈ G.lieC)
    {P Q : ℝ} :
    let D := S.ef ⁻¹' ΩD
    let grad := fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (v i.2)
    landauValueNorm w (σ - 1) (vectorDirichletDP hG S V D v) ≤ P →
    landauValueNorm w (σ - 1) (constraintOp S (fun _ => True) logM V 1 v) ≤ Q →
    (∀ μ x, x ∉ bondsOf D μ → v μ x = 0) →
    (∀ μ x, x ∈ bondsOf D μ →
      DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) v μ x =
        physicalVectorDivergence false (aC S) V J μ x + p μ x) →
    ∀ (y : Bp S) (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S))) (μ ν : Fin 4),
      2 ≤ S.toDomSeq.sc y.1 → Blocks.dinf y.1 x < S.L^(S.toDomSeq.sc y.1) →
      Blocks.d1 x x' ≤ S.L^(S.toDomSeq.sc y.1 - 2) → IsShortest x x' γ →
      w y * ‖Ad (V.hol γ) (grad (ν, μ) x') - grad (ν, μ) x‖ ≤
        retainedHolderNeighbourConstant S δ * (a0 S * aB S y)^σ *
          ((S.L : ℝ)^4 * InteriorSchauder.CI β *
            ((1 + retainedSolutionCurvatureConstant S.L N) * landauValueNorm w (σ + 1) v +
              landauValueNorm w σ grad + landauValueNorm w (σ - 1) p + P + Q +
                ∑ κ, landauLocalHolderNorm V w β σ (J κ))) *
            ((Blocks.d1 x x' : ℝ) / aB S y)^β := by
  intro D grad hP hQ hvD heq y x x' γ μ ν hy hx hd hp
  let K := S.L^(S.toDomSeq.sc y.1 - 2)
  let a := a0 S * aB S y
  let EL := retainedHolderNeighbourConstant S δ
  let W := EL * a^σ
  let Nv := landauValueNorm w (σ + 1) v
  let N₁ := landauValueNorm w σ grad
  let Np := landauValueNorm w (σ - 1) p
  let NJ (κ : Fin 4) := landauLocalHolderNorm V w β σ (J κ)
  let C := retainedSolutionCurvatureConstant S.L N
  let B := (1 + C) * Nv + N₁ + Np + P + Q
  let T := W * B / w y
  let Λ (κ : Fin 4) := W * NJ κ / w y
  let ρ := retainedSolutionRemainder hG D V v p
  have ha : 0 < a := mul_pos (a0_pos S) (aB_pos S y)
  have hW : 0 ≤ W := mul_nonneg (by unfold EL retainedHolderNeighbourConstant; positivity)
    (Real.rpow_nonneg ha.le σ)
  have hNv : 0 ≤ Nv := solution_holder_norm_nonneg w (fun y => (hw.1 y).le) _ v
  have hN₁ : 0 ≤ N₁ := solution_holder_norm_nonneg w (fun y => (hw.1 y).le) _ grad
  have hNp : 0 ≤ Np := solution_holder_norm_nonneg w (fun y => (hw.1 y).le) _ p
  have hP₀ := (solution_holder_norm_nonneg w (fun y => (hw.1 y).le) _
    (vectorDirichletDP hG S V D v)).trans hP
  have hQ₀ := (solution_holder_norm_nonneg w (fun y => (hw.1 y).le) _
    (constraintOp S (fun _ => True) logM V 1 v)).trans hQ
  have hC : 0 ≤ C := by dsimp only [C, retainedSolutionCurvatureConstant]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hT : 0 ≤ T := div_nonneg (mul_nonneg hW hB) (hw.1 y).le
  have hΛ (κ : Fin 4) : 0 ≤ Λ κ := div_nonneg
    (mul_nonneg hW (solution_holder_local_norm_nonneg V w hw.1 β σ (J κ) y)) (hw.1 y).le
  have hCNv := mul_nonneg hC hNv
  have hNvB : Nv ≤ B := by dsimp only [B]; nlinarith only [hN₁, hNp, hP₀, hQ₀, hCNv]
  have hN₁B : N₁ ≤ B := by dsimp only [B]; nlinarith only [hNv, hNp, hP₀, hQ₀, hCNv]
  have hR : Np + C * Nv + P + Q ≤ B := by dsimp only [B]; linarith only [hNv, hN₁]
  have hσabs : |σ| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
  have hGauge' := retained_solution_local_gauge hG hGauge hTor y x hy hx
  have hν (z : Fine) (hz : z ∈ solutionHolderEquationCube x K) :
      Lap (aC S) V (v μ) z = (∑ κ, Dbw (aC S) V κ (J κ μ) z) + ρ μ z :=
    retained_solution_component_equation hG D V hV v p J hv hvD heq μ z
      (retained_solution_equation_bond ΩD hWide hRM y x hy hx z hz μ)
  have hChart (z : Fine) (hz : z ∈ solutionHolderCube x K) : z ∈ schauderCube y 4 :=
    retained_solution_chart_in_cube y x hy hx hz
  have hVal (z : Fine) (hz : z ∈ solutionHolderCube x K) : ‖v μ z‖ ≤ T * a := by
    have hh := retained_solution_cube_norm hδ (show |σ + 1| ≤ 4 from abs_le.2 ⟨by linarith, by linarith⟩)
      hRM w hw v y μ z (hChart z hz)
    change w y * ‖v μ z‖ ≤ EL * a^(σ + 1) * Nv at hh
    rw [Real.rpow_add ha, Real.rpow_one] at hh
    have hwb := mul_le_mul_of_nonneg_left hNvB (mul_nonneg hW ha.le)
    have hh' : w y * ‖v μ z‖ ≤ W * B * a := by
      calc
        _ ≤ _ := hh
        _ = (W * a) * Nv := by dsimp only [W]; ring
        _ ≤ (W * a) * B := hwb
        _ = _ := by ring
    rw [show T * a = W * B * a / w y by dsimp only [T]; ring]
    exact (le_div_iff₀ (hw.1 y)).2 ((mul_comm _ _).le.trans hh')
  have hGrad (i : Fin 4) (z : Fine) (hz : z ∈ solutionHolderCube x K)
      (_ : z + unit _ i ∈ solutionHolderCube x K) : ‖Dfw (aC S) V i (v μ) z‖ ≤ T := by
    have hh := retained_solution_cube_norm hδ hσabs hRM w hw grad y (i, μ) z (hChart z hz)
    change ‖Dfw (aC S) V i (v μ) z‖ ≤ W * B / w y
    apply (le_div_iff₀ (hw.1 y)).2
    exact (mul_comm _ _).le.trans (hh.trans (mul_le_mul_of_nonneg_left hN₁B hW))
  have hRho (z : Fine) (hz : z ∈ solutionHolderEquationCube x K) : ‖ρ μ z‖ ≤ T / a := by
    have hh := retained_solution_remainder_cube hG hGroup V v p hδ hσ hσ' hRM w hw D hP hQ
      y x hy hx hGauge' μ z hz
    have hScale : a^(σ - 1) = a^σ / a := by
      rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_neg ha.le, Real.rpow_one, div_eq_mul_inv]
    change w y * ‖ρ μ z‖ ≤ EL * a^(σ - 1) * (Np + C * Nv + P + Q) at hh
    rw [hScale] at hh
    change ‖ρ μ z‖ ≤ (W * B / w y) / a
    rw [div_right_comm]
    apply (le_div_iff₀ (hw.1 y)).2
    refine (mul_comm _ _).le.trans (hh.trans ((mul_le_mul_of_nonneg_left hR
      (mul_nonneg (by dsimp only [EL, retainedHolderNeighbourConstant]; positivity)
        (div_nonneg (Real.rpow_nonneg ha.le _) ha.le))).trans_eq ?_))
    dsimp only [W]
    ring
  have hSrc (κ : Fin 4) (z : Fine) (hz : z ∈ solutionHolderCube x K) : ‖J κ μ z‖ ≤ Λ κ := by
    apply (le_div_iff₀ (hw.1 y)).2
    exact (mul_comm _ _).le.trans
      ((retained_solution_source_cube_bounds hδ hσabs hβ.le hRM w hw V (J κ) y hy z (hChart z hz)).1 μ)
  have hMod (κ : Fin 4) (z z' : Fine) (path : List (Bond (SequenceAverages.N0 S)))
      (hz : z ∈ solutionHolderCube x K) (_ : z' ∈ solutionHolderCube x K)
      (hl : Blocks.d1 z z' ≤ K) (hpath : IsShortest z z' path) :
      ‖Ad (V.hol path) (J κ μ z') - J κ μ z‖ ≤ Λ κ * ((Blocks.d1 z z' : ℝ) / K)^β := by
    rw [show Λ κ * ((Blocks.d1 z z' : ℝ) / K)^β =
      W * NJ κ * ((Blocks.d1 z z' : ℝ) / K)^β / w y by dsimp only [Λ]; ring]
    apply (le_div_iff₀ (hw.1 y)).2
    exact (mul_comm _ _).le.trans ((retained_solution_source_cube_bounds hδ hσabs hβ.le hRM w hw V
      (J κ) y hy z (hChart z hz)).2 μ z' path hl hpath)
  have hNear := retained_solution_near_on_tile V y x hy hTor hβ hβ₁ hT Λ hΛ (v μ)
    (ρ μ) (fun κ => J κ μ) hGauge' hν hVal hGrad hRho hSrc hMod x' γ hd hp ν
  refine (mul_le_mul_of_nonneg_left hNear (hw.1 y).le).trans_eq ?_
  have hΛsum : ∑ κ, Λ κ = W / w y * ∑ κ, NJ κ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun κ _ => by dsimp only [Λ]; ring
  change w y * ((S.L : ℝ)^4 * InteriorSchauder.CI β * (T + ∑ κ, Λ κ) *
    ((Blocks.d1 x x' : ℝ) / aB S y)^β) =
    W * ((S.L : ℝ)^4 * InteriorSchauder.CI β * (B + ∑ κ, NJ κ)) *
      ((Blocks.d1 x x' : ℝ) / aB S y)^β
  rw [hΛsum]
  dsimp only [T]
  field_simp [(hw.1 y).ne']

/-- The simple transported oscillation bound covers every pair outside
the smaller-scale interior estimate, including determining scale one. -/
theorem retained_solution_far_on_tile {ι : Type} [Finite ι]
    (V : Cfg) (hTrans : RetainedSolutionTransports V) (f : ι → Fine → Mat)
    {δ β σ : ℝ} (hδ : 0 < δ) (hβ : 0 < β) (hβ₁ : β < 1) (hσ : |σ| ≤ 4)
    (hRM : 4 * (S.L : ℝ)^2 ≤ RM)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (δ / 8) w)
    (y : Bp S) (i : ι) (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S)))
    (hx : Blocks.dinf x y.1 < S.L^S.toDomSeq.sc y.1)
    (hx' : Blocks.dinf x' y.1 < S.L^S.toDomSeq.sc y.1)
    (hne : x ≠ x') (hd : Blocks.d1 x x' ≤ S.L^S.toDomSeq.sc y.1) (hp : IsShortest x x' γ)
    (hFar : ¬ (2 ≤ S.toDomSeq.sc y.1 ∧ Blocks.d1 x x' ≤ S.L^(S.toDomSeq.sc y.1 - 2))) :
    w y * ‖Ad (V.hol γ) (f i x') - f i x‖ ≤
      3 * (S.L : ℝ)^2 *
        (retainedHolderNeighbourConstant S δ * (a0 S * aB S y)^σ * landauValueNorm w σ f) *
          ((Blocks.d1 x x' : ℝ) / aB S y)^β := by
  let j := S.toDomSeq.sc y.1
  let r := Blocks.d1 x x'
  let W := retainedHolderNeighbourConstant S δ * (a0 S * aB S y)^σ * landauValueNorm w σ f
  have hx₀ : x ∈ schauderCube y 4 := by
    change Blocks.dinf x y.1 ≤ 4 * S.L^j
    have hpos : 0 < S.L^j := pow_pos S.Lpos _
    change Blocks.dinf x y.1 < S.L^j at hx
    omega
  have hx₁ : x' ∈ schauderCube y 4 := by
    change Blocks.dinf x' y.1 ≤ 4 * S.L^j
    have hpos : 0 < S.L^j := pow_pos S.Lpos _
    change Blocks.dinf x' y.1 < S.L^j at hx'
    omega
  have hf₀ := retained_solution_cube_norm hδ hσ hRM w hw f y i x hx₀
  have hf₁ := retained_solution_cube_norm hδ hσ hRM w hw f y i x' hx₁
  have hW : 0 ≤ W := (mul_nonneg (hw.1 y).le (norm_nonneg _)).trans hf₀
  have ht := hTrans y x (Or.inl (by rwa [Blocks.dinf_comm])) γ hp.1 (hp.2.2.trans_le hd) (f i x')
  have hOsc : w y * ‖Ad (V.hol γ) (f i x') - f i x‖ ≤ 3 * W := by
    have hs : ‖Ad (V.hol γ) (f i x') - f i x‖ ≤ 2 * ‖f i x'‖ + ‖f i x‖ :=
      (norm_sub_le _ _).trans (add_le_add ht le_rfl)
    calc
      _ ≤ w y * (2 * ‖f i x'‖ + ‖f i x‖) := mul_le_mul_of_nonneg_left hs (hw.1 y).le
      _ = 2 * (w y * ‖f i x'‖) + w y * ‖f i x‖ := by ring
      _ ≤ 2 * W + W := add_le_add (mul_le_mul_of_nonneg_left hf₁ (by norm_num)) hf₀
      _ = _ := by ring
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL : (1 : ℝ) ≤ S.L := by linarith
  have hr₀ : (1 : ℝ) ≤ r := by exact_mod_cast Transports.d1_pos hne
  have hClose : (r : ℝ) ≤ aB S y := by
    unfold aB
    exact_mod_cast hd
  have hFar' : aB S y / (S.L : ℝ)^2 < r := by
    apply (div_lt_iff₀ (by positivity : 0 < (S.L : ℝ)^2)).2
    by_cases hj : 2 ≤ j
    · have hr : S.L^(j - 2) < r := lt_of_not_ge fun hh => hFar ⟨hj, hh⟩
      have hScale : aB S y = (S.L : ℝ)^(j - 2) * (S.L : ℝ)^2 := by
        unfold aB
        rw [← pow_add, Nat.sub_add_cancel hj]
      rw [hScale]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hr) (by positivity)
    · have hPow : aB S y ≤ (S.L : ℝ) := by
        unfold aB
        change (S.L : ℝ)^j ≤ (S.L : ℝ)
        simpa only [pow_one] using pow_le_pow_right₀ hL (show j ≤ 1 by omega)
      have hl : (S.L : ℝ) < (S.L : ℝ)^2 := by nlinarith
      exact (hPow.trans_lt hl).trans_le (le_mul_of_one_le_left (sq_nonneg _) hr₀)
  have hMod := InteriorSchauder.far_pairs hL (aB_pos S y) hFar' hClose hW hβ.le hβ₁.le
  exact hOsc.trans hMod

/-- The weighted Hölder estimate for a solution of the retained
Dirichlet vector equation with four divergence-form source terms. -/
theorem retained_solution_holder {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    RetainedSolutionHolderTheorem (S := S) hG := by
  unfold RetainedSolutionHolderTheorem
  intro ΩD U V δ β₀ β ε B₀ Bβ B'₀ B'β qQ σ w hδ hβ hβ₁ hqQ hσ hσ' hB₀ hWide hRM hTor
    hw hBounds hV hGauge hTrans hQ v p J hv D hvD heq grad
  have hRM₄ := (le_max_left _ _).trans hRM
  have hRMSum := (le_max_left _ _).trans ((le_max_right _ _).trans hRM)
  have hRMLog := (le_max_right _ _).trans ((le_max_right _ _).trans hRM)
  have hσabs : |σ| ≤ 4 := abs_le.2 ⟨by linarith, by linarith⟩
  let EL := retainedHolderNeighbourConstant S δ
  let Bg := retainedGlobalBoundConstant S δ B₀
  let Cv := retainedSolutionCurvatureConstant S.L N
  let C := 1 + Cv + qQ + 8 * EL * Bg + 6 * (S.L : ℝ)
  let Θ := (S.L : ℝ)^4 * (3 + InteriorSchauder.CI β)
  let Nv := landauValueNorm w (σ + 1) v
  let N₁ := landauValueNorm w σ grad
  let Np := landauValueNorm w (σ - 1) p
  let NJ := ∑ κ, landauLocalHolderNorm V w β σ (J κ)
  let R := Nv + N₁ + NJ + Np
  let Pg := Bg * (8 * EL * N₁)
  let Qg := qQ * Nv
  have hGlobal := (retained_global_bounds (S := S) hG hBounds hδ hB₀ hRMLog hRMSum).1
  have hPg := retained_solution_projection_bound hG ΩD V hV hδ hσabs hRM₄ w hw hTrans v hv hGlobal
  have hQg := hQ v
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hCI := InteriorSchauder.CI_nonneg hβ hβ₁
  have hEL : 0 ≤ EL := by unfold EL retainedHolderNeighbourConstant; positivity
  have hBg : 0 ≤ Bg := by dsimp only [Bg, retainedGlobalBoundConstant, Summation.ContSeq.c1]; positivity
  have hCv : 0 ≤ Cv := by unfold Cv retainedSolutionCurvatureConstant; positivity
  have hNv : 0 ≤ Nv := solution_holder_norm_nonneg w (fun y => (hw.1 y).le) _ v
  have hN₁ : 0 ≤ N₁ := solution_holder_norm_nonneg w (fun y => (hw.1 y).le) _ grad
  have hNp : 0 ≤ Np := solution_holder_norm_nonneg w (fun y => (hw.1 y).le) _ p
  let y₀ : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  have hNJ : 0 ≤ NJ := Finset.sum_nonneg fun κ _ =>
    solution_holder_local_norm_nonneg V w hw.1 β σ (J κ) y₀
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hN₁R : N₁ ≤ R := by dsimp only [R]; linarith
  have hC : 1 ≤ C := by
    have hPg₀ := mul_nonneg hEL hBg
    dsimp only [C]
    linarith
  have hΘ : 1 ≤ Θ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (by linarith)
  have hThetaNear : (S.L : ℝ)^4 * InteriorSchauder.CI β ≤ Θ :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hThetaFar : 3 * (S.L : ℝ)^2 ≤ Θ := by
    calc
      _ ≤ 3 * (S.L : ℝ)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide)) (by norm_num)
      _ = (S.L : ℝ)^4 * 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hBR : (1 + Cv) * Nv + N₁ + Np + Pg + Qg + NJ ≤ C * R := by
    have hELBg : 0 ≤ EL * Bg := mul_nonneg hEL hBg
    have hC₀ : 1 + Cv + qQ ≤ C := by dsimp only [C]; linarith
    have hC₁ : 1 + 8 * EL * Bg ≤ C := by dsimp only [C]; linarith
    calc
      _ = (1 + Cv + qQ) * Nv + (1 + 8 * EL * Bg) * N₁ + NJ + Np := by
        dsimp only [Pg, Qg]
        ring
      _ ≤ C * Nv + C * N₁ + C * NJ + C * Np := add_le_add
        (add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right hC₀ hNv) (mul_le_mul_of_nonneg_right hC₁ hN₁))
          (le_mul_of_one_le_left hNJ hC))
        (le_mul_of_one_le_left hNp hC)
      _ = _ := by dsimp only [R]; ring
  let W (y : Bp S) := EL * (a0 S * aB S y)^σ
  let A (y : Bp S) := W y * N₁ / w y
  let H (y : Bp S) := W y * (Θ * (C * R)) / w y
  have hW (y : Bp S) : 0 ≤ W y :=
    mul_nonneg hEL (Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le σ)
  have hΘCR : 0 ≤ Θ * (C * R) := mul_nonneg (zero_le_one.trans hΘ)
    (mul_nonneg (zero_le_one.trans hC) hR)
  have hA (y : Bp S) : 0 ≤ A y := div_nonneg (mul_nonneg (hW y) hN₁) (hw.1 y).le
  have hH (y : Bp S) : 0 ≤ H y := div_nonneg (mul_nonneg (hW y) hΘCR) (hw.1 y).le
  apply retained_local_holder_norm_le V w (fun y => (hw.1 y).le) β σ grad A H _ hA hH
  · intro y i x hx
    have hx₀ : x ∈ schauderCube y 4 := by
      have ht : 0 < S.L^S.toDomSeq.sc y.1 := pow_pos S.Lpos _
      change Blocks.dinf x y.1 ≤ 4 * S.L^S.toDomSeq.sc y.1
      omega
    have ht := retained_solution_cube_norm hδ hσabs hRM₄ w hw grad y i x hx₀
    exact (le_div_iff₀ (hw.1 y)).2 ((mul_comm _ _).le.trans ht)
  · intro y i x x' γ hx hx' hne hd hp
    let t := ((Blocks.d1 x x' : ℝ) / aB S y)^β
    have htn : 0 ≤ t := Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _
    have hBound : w y * ‖Ad (V.hol γ) (grad i x') - grad i x‖ ≤ W y * (Θ * (C * R)) * t := by
      by_cases hn : 2 ≤ S.toDomSeq.sc y.1 ∧ Blocks.d1 x x' ≤ S.L^(S.toDomSeq.sc y.1 - 2)
      · have hh := retained_solution_near_weighted hG (AverageHolo.carrier_le_complexified G hGc hconn)
          ΩD hWide V hV hGauge hδ hβ hβ₁ hσ hσ' hRM₄ hTor w hw v p J hv hPg hQg hvD heq
          y x x' γ i.2 i.1 hn.1 (by rwa [Blocks.dinf_comm]) hn.2 hp
        have hCoef : (S.L : ℝ)^4 * InteriorSchauder.CI β *
            ((1 + Cv) * Nv + N₁ + Np + Pg + Qg + NJ) ≤ Θ * (C * R) :=
          mul_le_mul hThetaNear hBR (by dsimp only [Pg, Qg]; positivity) (zero_le_one.trans hΘ)
        exact hh.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCoef (hW y)) htn)
      · have hh := retained_solution_far_on_tile V hTrans grad hδ hβ hβ₁ hσabs hRM₄ w hw
          y i x x' γ hx hx' hne hd hp hn
        have hN₁C := hN₁R.trans (le_mul_of_one_le_left hR hC)
        have hCoef : 3 * (S.L : ℝ)^2 * N₁ ≤ Θ * (C * R) :=
          mul_le_mul hThetaFar hN₁C hN₁ (zero_le_one.trans hΘ)
        refine hh.trans (mul_le_mul_of_nonneg_right ?_ htn)
        calc
          _ = W y * (3 * (S.L : ℝ)^2 * N₁) := by dsimp only [W, N₁]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hCoef (hW y)
    rw [show t * H y = W y * (Θ * (C * R)) * t / w y by dsimp only [H]; ring]
    exact (le_div_iff₀ (hw.1 y)).2 ((mul_comm _ _).le.trans hBound)
  · intro y
    have ha : 0 < a0 S * aB S y := mul_pos (a0_pos S) (aB_pos S y)
    have hAinv : (a0 S * aB S y)^(-σ) * (a0 S * aB S y)^σ = 1 := by
      rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
    have hC₁ : N₁ ≤ Θ * R := hN₁R.trans (le_mul_of_one_le_left hR hΘ)
    calc
      _ = ((a0 S * aB S y)^(-σ) * (a0 S * aB S y)^σ) *
          (EL * (N₁ + Θ * (C * R))) := by
        dsimp only [A, H, W]
        field_simp [(hw.1 y).ne']
      _ = EL * (N₁ + Θ * (C * R)) := by rw [hAinv, one_mul]
      _ ≤ EL * (Θ * R + Θ * (C * R)) := mul_le_mul_of_nonneg_left (add_le_add_left hC₁ _) hEL
      _ = _ := by
        dsimp only [retainedSolutionHolderConstant, EL, Θ, C, Bg, Cv, R, Nv, N₁, NJ, Np,
          retainedHolderNeighbourConstant, grad]
        ring

end

end CoreLean.WalkLocal
