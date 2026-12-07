import CoreLean.LocalUnitsCubeSetting
import CoreLean.WalkVectorDirichlet

/-! # `lem:local-units`(iii): the operator `G_□` as the Green operator of the reblocked local sequence

BALABAN_CORE.tex, l. 10047: "By Lemma `cube-setting` with `r = 0`, Proposition `divergence-operators` … hold for the
local sequence of `□`, with the second entry `0`." The Lean `G_□` (`vectorCubeGreen`) is the compressed inverse of
`DeltaAD` of the local sequence `cubeT` with the Dirichlet domain `scalarCubeDir`; it is that of the reblocked sequence
`cubeTR` (`vectorCubeGreen_eq_GsD`), whose Dirichlet domain is the clipped domain of `lem:cube-setting`
(`scalarCubeDir_eq`). -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators PartitionUnity
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The Dirichlet domain of `G_□`** is the clipped domain of `lem:cube-setting` (`Ω₀(□) ∩ Ω_D`). -/
lemma scalarCubeDir_eq {q : (WalkBridge.toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    scalarCubeDir (S := S) hM hR hme heM hD q =
      S.ef ⁻¹' cubeSmallFieldDomain hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) ΩD := by
  classical
  unfold scalarCubeDir
  refine (dite_eq_left hq).trans ?_
  ext x
  rfl

/-- **`G_□` is the Green operator `GsD` of the reblocked local sequence** at the cube's Dirichlet domain. -/
lemma vectorCubeGreen_eq_GsD (U : Config N (SequenceAverages.N0 S)) {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m') :
    vectorCubeGreen hM hR hme heM hD hG U q =
      GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 (scalarCubeDir (S := S) hM hR hme heM hD q)
        (Complex.ofReal_ne_zero.2
          (SequenceAverages.a0_pos (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)).ne') := by
  classical
  have h : vectorCubeOp hM hR hme heM hD hG U q =
      DeltaAD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
        (fun W => LogM (W : Mat)) U 1 (scalarCubeDir (S := S) hM hR hme heM hD q)
        (Complex.ofReal_ne_zero.2
          (SequenceAverages.a0_pos (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)).ne') := by
    unfold vectorCubeOp
    exact dite_eq_left hq
  unfold vectorCubeGreen
  rw [h]
  rfl

omit [NeZero N] in
include hG in
/-- **The second entry `0`** satisfies the divergence witness with `γ = 0` (`K = ψ = p = 0`). -/
lemma zero_divergence_witness (T : SeqDom) (V : Config N (SequenceAverages.N0 T)) (β : ℝ) :
    RetainedPairDivergenceWitness (S := T) G V (landauDivergenceCurrent V 0 0 0) β 0 0 0 0 := by
  have h0 : (0 : Mat) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  refine ⟨fun _ _ _ => h0, fun _ _ _ => by simp, fun _ => h0, fun _ _ => h0, rfl, fun y => ⟨0, 0, le_rfl, le_rfl, by simp, fun x _ i => by simp,
      fun x x' γ' _ _ _ _ _ i => by simp [Ad]⟩, fun y => ⟨0, 0, le_rfl, le_rfl, by simp, fun x _ i => by simp,
      fun x x' γ' _ _ _ _ _ i => by simp [Ad]⟩, fun μ x => by simp⟩

omit [NeZero N] in
/-- The constant weight `1` has every nonnegative rate. -/
lemma one_weightOfRate (T : SeqDom) {δ : ℝ} (hδ : 0 ≤ δ) : landauWeightOfRate (S := T) δ (fun _ => 1) :=
  ⟨fun _ => one_pos, fun y z => by
    rw [mul_one]
    exact Real.one_le_exp (mul_nonneg hδ (dB_nonneg T y z))⟩

/-- **The bounds of `eq:divergence-source-bound` and `eq:divergence-source-holder` for `G` at the weight `1`**, read off
`RetainedDivergenceOperatorsAt` (`prop:divergence-operators`(ii), (iii) with `G_♯ = G`). -/
lemma divAt_green_weight_one {T : SeqDom} {Ω : Set (Tor (ellT T.L T.mT))} {U : Config N (SequenceAverages.N0 T)}
    {X : Form1 N (SequenceAverages.N0 T)} {K : Form2 N (SequenceAverages.N0 T)} {ψ : Form0 N (SequenceAverages.N0 T)}
    {p : Form1 N (SequenceAverages.N0 T)} {δ Bg θ Bd κ γb CT α₁ β γ CQ : ℝ}
    (h : RetainedDivergenceOperatorsAt (S := T) hG Ω U X K ψ p δ Bg θ Bd κ γb CT α₁ β γ CQ) (hδ : 0 ≤ δ)
    (K' : Form2 N (SequenceAverages.N0 T)) (ψ' : Form0 N (SequenceAverages.N0 T))
    (p' : Form1 N (SequenceAverages.N0 T)) :
    let D := T.ef ⁻¹' Ω
    let V := AverageHolo.moveC U (truncD T D X)
    let u := GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D (PairConcrete.aC_ne T)
      (landauDivergenceCurrent V K' ψ' p')
    landauFieldNorm V (fun _ => 1) u ≤ Bd * retainedDivergenceOperatorSourceNorm V (fun _ => 1) β K' ψ' p' ∧
      retainedDivergenceOperatorGradientNorm V (fun _ => 1) β u ≤
        Bd * retainedDivergenceOperatorSourceNorm V (fun _ => 1) β K' ψ' p' :=
  h.2.1 _ List.mem_cons_self (fun _ => 1) (one_weightOfRate T (by positivity)) K' ψ' p'

omit [NeZero N] in
/-- The backward neighbours of the sites of `D` lie in `nearD D`. -/
lemma sub_unit_mem_nearD {T : SeqDom} {D : Set (Site (SequenceAverages.N0 T))} {x : Site (SequenceAverages.N0 T)}
    (hx : x ∈ D) (ν : Fin 4) : x - unit _ ν ∈ nearD T D := by
  refine ⟨x, hx, ?_⟩
  have h := dinf_add_unit (x - unit _ ν) ν
  rw [sub_add_cancel] at h
  rwa [Blocks.dinf_comm]

omit [NeZero N] in
include hG in
/-- **The current read on the Dirichlet domain** depends on the configuration on the bonds of `nearD D` only:
`π_D(D^*_UK + D_Uψ + p) = π_D(D^*_VK + D_Vψ + p)` if `U = V` there. -/
lemma piF1_current_congr {T : SeqDom} {D : Set (Site (SequenceAverages.N0 T))}
    {U V : Config N (SequenceAverages.N0 T)} (hUV : ∀ μ x, x ∈ nearD T D → U μ x = V μ x)
    (K : Form2 N (SequenceAverages.N0 T)) (ψ : Form0 N (SequenceAverages.N0 T))
    (p : Form1 N (SequenceAverages.N0 T)) :
    piF1 hG D (landauDivergenceCurrent U K ψ p) = piF1 hG D (landauDivergenceCurrent V K ψ p) := by
  funext μ x
  show (bondsOf D μ).indicator (fun z => piProj hG (landauDivergenceCurrent U K ψ p μ z)) x =
    (bondsOf D μ).indicator (fun z => piProj hG (landauDivergenceCurrent V K ψ p μ z)) x
  by_cases hx : x ∈ bondsOf D μ
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    have h1 : U μ x = V μ x := hUV μ x (mem_nearD_of_mem hx.1)
    have h2 : ∀ ν, U.val ⟨x, ν, false⟩ = V.val ⟨x, ν, false⟩ := fun ν => by
      simp only [Config.val, Bool.false_eq_true, ↓reduceIte]
      rw [hUV ν (x - unit _ ν) (sub_unit_mem_nearD hx.1 ν)]
    simp only [landauDivergenceCurrent, Pi.add_apply, Ds2, D0, Dfw, Dbw, h1, h2]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]

/-- **`G` reads the configuration on `nearD D` only** (`cube_small_field_operators_agree`). -/
lemma GsD_frame_congr {T : SeqDom} {D : Set (Site (SequenceAverages.N0 T))}
    {U V : Config N (SequenceAverages.N0 T)} (hRM : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) (hWideD : WideDom T D)
    (hUV : ∀ μ x, x ∈ nearD T D → U μ x = V μ x) :
    GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (PairConcrete.aC_ne T) =
      GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 D (PairConcrete.aC_ne T) :=
  (cube_small_field_operators_agree hG D U V hRM hn hWideD hUV).vector

/-! ### The source `𝔰' = (hK', hψ', hp' + c)` with `h_□f_𝔰 = f_{𝔰'}` -/

section Leibniz

variable {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (h : Site n → ℝ)

omit [NeZero N] in
/-- `h(x)D^*_ν f(x) = D^*_ν(hf)(x) − a⁻¹(h(x − e_ν) − h(x))Ad_{U(x, x−e_ν)}f(x − e_ν)`. -/
lemma smul_Dbw (ν : Fin 4) (f : Form0 N n) (x : Site n) :
    ((h x : ℝ) : ℂ) • Dbw a U ν f x =
      Dbw a U ν (fun z => ((h z : ℝ) : ℂ) • f z) x -
        (a⁻¹ * ((h (x - unit n ν) - h x : ℝ) : ℂ)) • Ad (U.val ⟨x, ν, false⟩) (f (x - unit n ν)) := by
  simp only [Dbw, Ad_smul, smul_sub, smul_smul, Complex.ofReal_sub]
  module

omit [NeZero N] in
/-- `h(x)D_μψ(x) = D_μ(hψ)(x) − a⁻¹(h(x + e_μ) − h(x))Ad_{U_μ(x)}ψ(x + e_μ)`. -/
lemma smul_Dfw (μ : Fin 4) (f : Form0 N n) (x : Site n) :
    ((h x : ℝ) : ℂ) • Dfw a U μ f x =
      Dfw a U μ (fun z => ((h z : ℝ) : ℂ) • f z) x -
        (a⁻¹ * ((h (x + unit n μ) - h x : ℝ) : ℂ)) • Ad (U μ x) (f (x + unit n μ)) := by
  simp only [Dfw, Ad_smul, smul_sub, smul_smul, Complex.ofReal_sub]
  module

/-- **The commutator terms `c`** of `h f_𝔰 = f_{𝔰'}`: the transported values of `K` and `ψ` times the differences of
`h`. -/
def leibnizC (K : Form2 N n) (ψ : Form0 N n) : Form1 N n := fun μ x =>
  -(∑ ν, if ν ≠ μ then
      (a⁻¹ * ((h (x - unit n ν) - h x : ℝ) : ℂ)) • Ad (U.val ⟨x, ν, false⟩) (K ν μ (x - unit n ν)) else 0) -
    (a⁻¹ * ((h (x + unit n μ) - h x : ℝ) : ℂ)) • Ad (U μ x) (ψ (x + unit n μ))

omit [NeZero N] in
/-- **`h f_𝔰 = f_{𝔰'}`**: `h(D^*_UK + D_Uψ + p) = D^*_U(hK) + D_U(hψ) + (hp + c)` (core l. 10047). -/
lemma leibniz_current (K : Form2 N n) (ψ : Form0 N n) (p : Form1 N n) :
    (fun μ x => ((h x : ℝ) : ℂ) • (Ds2 a U K + D0 a U ψ + p) μ x) =
      Ds2 a U (fun μ ν x => ((h x : ℝ) : ℂ) • K μ ν x) + D0 a U (fun x => ((h x : ℝ) : ℂ) • ψ x) +
        ((fun μ x => ((h x : ℝ) : ℂ) • p μ x) + leibnizC a U h K ψ) := by
  funext μ x
  simp only [Pi.add_apply, Ds2, D0, smul_add, Finset.smul_sum, leibnizC]
  rw [smul_Dfw]
  have hs : ∀ ν, ((h x : ℝ) : ℂ) • (if ν ≠ μ then Dbw a U ν (K ν μ) x else 0) =
      (if ν ≠ μ then Dbw a U ν (fun z => ((h z : ℝ) : ℂ) • K ν μ z) x else 0) -
        (if ν ≠ μ then (a⁻¹ * ((h (x - unit n ν) - h x : ℝ) : ℂ)) •
          Ad (U.val ⟨x, ν, false⟩) (K ν μ (x - unit n ν)) else 0) := fun ν => by
    split_ifs
    · exact smul_Dbw a U h ν (K ν μ) x
    · simp
  simp only [hs, Finset.sum_sub_distrib]
  abel

end Leibniz

end

end CoreLean.WalkLocal
