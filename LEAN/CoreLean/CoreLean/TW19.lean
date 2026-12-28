module

public import CoreLean.WalkEnds0
public import CoreLean.TW10
public import CoreLean.TW15
public import CoreLean.TW17
public import CoreLean.TW18

@[expose] public section

/-! # `lem:transposed-walks`(iii): (W1) on the reversed walks

BALABAN_CORE.tex, proof of `lem:transposed-walks`(iii) (l. 10146–10166). The block norm of the term
`(0, G'^T_ωΔ_𝐔s₂, 0)` of a reversed walk at a point `y` near its first cube is at most
`B_wθ^{|ω|}Σ_{y' near the last cube}e^{-δd_ω(y, y')}[s]_{y'}`, exponent `0`: for the walk `(□)` by `len0_iii`
(the term `(2 + 8C_h)[s]_y` is the term `y' = y` of the sum, `d_ω(y, y) = 0`), for a walk of positive length by
`pos_iii`, the rates through `rev_isLow_nil` and `rev_isLow` (`transposed_bound_iii`).
* `iii_apply`, `transposed_bound_iii`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The operator `(K, f, ψ) ↦ (0, T Lf, 0)`. -/
lemma iii_apply (T L : (Fine → Mat) →L[ℂ] (Fine → Mat))
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    (((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((T.comp L).prod (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))).comp
      (ContinuousLinearMap.fst ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _)) s =
      ((0 : Form2 N (SequenceAverages.N0 S)), T (L s.2.1), (0 : Form1 N (SequenceAverages.N0 S))) := rfl

open Classical in
/-- **(W1) of `lem:transposed-walks`(iii): the bound** of the block norm of a term `(0, G'^T_ωΔ_𝐔s₂, 0)` of the
reversed walk, at a function which vanishes off `Ω_D` and a configuration with frames of the cubes of the walk, a unit of the compressed local kernel of the
first cube, and transports doubling at most the norms on the blocks of the points of `𝐁` near it. -/
theorem transposed_bound_iii {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e)
    (hR₀ : 21 * S.L ≤ S.L ^ (e - m')) {RW : ℕ}
    {α C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ x y, |PartitionUnity.prof x - PartitionUnity.prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b,
      |PartitionUnity.prof (x + a + b) - PartitionUnity.prof (x + a) -
        PartitionUnity.prof (x + b) + PartitionUnity.prof x| ≤ C₂ * (|a| * |b|))
    {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    {B K c Kt Bw θ δ : ℝ} (hB : 0 ≤ B) (hCoef : bSE S S N (dsf0 S) C₁ C₂ ≤ B) (hK0 : 0 ≤ K)
    (hK : (1 + 12 * S.L * α) * ((2 ^ 15 * (S.L : ℝ) ^ 2 + 1 * Km1 S C₁ + 1) *
      Qc S N (dsf0 S) β * PE S S N (dsf0 S) C₁ C₂) ≤ K)
    (hKt0 : 0 ≤ Kt)
    (hKt : scalarTransposeTerminalHolderCoeffId S N (dsf0 S) α β C₁ (2 ^ 15 * (S.L : ℝ) ^ 2) 1 ≤ Kt)
    {ρ ε : ℝ} (hεdef : ε = Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hρdef : ρ = 7 / 8 * dsf0 S - 3 * ε)
    (hρε : 0 < ρ - ε) (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((ρ - ε) / 2 * S.dF x.1 z.1)) ≤ c)
    (hδ0 : 0 ≤ δ) (hδσ : δ ≤ (ρ - ε) / 2) (hθ : B * c ≤ θ)
    (hPos : (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
      (c * ((1 + B + 4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) * (S.L : ℝ) ^ 2)) ≤ Bw * θ)
    (hZero : (2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM)) +
      ((B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) * S.L +
        4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
          Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
          (Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
            257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
              Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))))) * S.L) ≤ Bw)
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l))
    (hFr : ∀ z ∈ q :: l, ∃ V : Config N (SequenceAverages.N0 S),
      (∀ ν x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
        x + unit _ ν ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → U ν x = V ν x) ∧
      RetainedScalarWalkData S hM hR hme heM hD V α ∧ (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
      CubeFrame hM hR hme heM hD U α z)
    (hK1 : (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piD (scalarCubeDir hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q)))
    (hW : ∀ z ∈ ptsB hM hR q, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1, ∀ Z : Mat,
      ‖Ad (Wf S U z.1 x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U z.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (hs : piD (S.ef ⁻¹' ΩD) s.2.1 = s.2.1) (y : Bp S)
    (hy : y.1 ∈ enl (scalarWalkRev hD RW Fact.out q l hq hc).first.1
      ((scalarWalkRev hD RW Fact.out q l hq hc).first.2 + 4)) :
    (divKind (N := N) (S := S) β).blk U ((((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        (((LinearMap.toContinuousLinearMap (scalarDirichletWalkTLinear hM hR hme heM hD U q l)).comp
          (LinearMap.toContinuousLinearMap (LapM U))).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))).comp
        (ContinuousLinearMap.fst ℂ _ _ ∘L ContinuousLinearMap.snd ℂ _ _)) s) y ≤
      Bw * θ ^ l.length * WalkLocal.vectorBlockSpacing S y.1 ^ (0 : ℤ) *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S =>
          y'.1 ∈ enl (scalarWalkRev hD RW Fact.out q l hq hc).last.1
            ((scalarWalkRev hD RW Fact.out q l hq hc).last.2 + 4)),
          Real.exp (-(δ * (scalarWalkRev hD RW Fact.out q l hq hc).dist y.1 y'.1)) *
            (divKind (N := N) (S := S) β).blk U s y' := by
  have hwide : SFBounds.WideDom S (S.ef ⁻¹' ΩD) := Fact.out
  have hds := dsf0_pos S
  have hε0 : 0 ≤ ε := hεdef ▸ div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le
  have hc0 : 0 ≤ c := by
    obtain ⟨y₀⟩ : Nonempty (Bp S) := ⟨y⟩
    exact (Finset.sum_nonneg fun z _ => (Real.exp_pos _).le).trans (hsum y₀)
  have hy9 : ∀ r : Cube S hM hR, y.1 ∈ enl r (0 + 4) → y.1 ∈ enl r 9 := fun r h => by
    have h4 : dist (S.ef y.1) (cubeC hM hR (q := r)) ≤ (((0 + 4 : ℕ) : ℝ) + 1) * sM S r.1 := h
    have := sM_pos (S := S) r.1
    show dist (S.ef y.1) (cubeC hM hR (q := r)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S r.1
    push_cast at h4 ⊢; linarith
  have hb : ∀ z, 0 ≤ (divKind (N := N) (S := S) β).blk U s z := divKind_blk_nonneg β U s
  rw [iii_apply, zpow_zero, mul_one, rev_last Fact.out hq hc]
  set ω := scalarWalkRev hD RW Fact.out q l hq hc with hω
  set Fq := Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q (0 + 4)) with hFq
  have hS0 : 0 ≤ ∑ y' ∈ Fq, Real.exp (-(δ * ω.dist y.1 y'.1)) * (divKind (N := N) (S := S) β).blk U s y' :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (hb z)
  have hsub : ptsB hM hR q ⊆ Fq := fun z hz =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, ptsB_mem_enl4 (hD := hD) hM₃ hq hz⟩
  obtain ⟨Vq, hUVq, hDataq, hVTq, hfq⟩ := hFr q List.mem_cons_self
  rcases hl : l.reverse with _ | ⟨qn, m⟩
  · have hl0 : l = [] := List.reverse_eq_nil_iff.1 hl
    subst hl0
    rw [rev_first_nil Fact.out hq hc] at hy
    have hz := len0_iii hM hR hme heM hD hLT hRM3 U Vq hM₃ hm he hR₀ hC₁ hLip hC₂ hSecond q hUVq hDataq hVTq hK1
      hW hβ₀ hβ₁ hB hCoef hK0 hK hKt0 hKt s hs y
    rw [← hεdef] at hz
    have hdist : ∀ z : Bp S, ω.dist y.1 z.1 ≤ S.dF y.1 z.1 := fun z =>
      rev_isLow_nil (RW := RW) hwide hM₃ hq hc y z (hy9 q hy)
    -- the term at `y`
    have hyF : y ∈ Fq := Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
    have hd0 : ω.dist y.1 y.1 = 0 :=
      le_antisymm ((hdist y).trans (le_of_eq (S.dF_self _))) (CoreLean.WalkFamilies.RWalk.dist_nonneg _ _ _)
    have h1 : (divKind (N := N) (S := S) β).blk U s y ≤
        ∑ y' ∈ Fq, Real.exp (-(δ * ω.dist y.1 y'.1)) * (divKind (N := N) (S := S) β).blk U s y' := by
      have := Finset.single_le_sum (f := fun y' => Real.exp (-(δ * ω.dist y.1 y'.1)) *
        (divKind (N := N) (S := S) β).blk U s y') (fun z _ => mul_nonneg (Real.exp_pos _).le (hb z)) hyF
      simpa [hd0] using this
    -- the sum over the points near `□`
    have hδ1 : δ ≤ 7 / 8 * dsf0 S - ε := by
      have : (ρ - ε) / 2 ≤ 7 / 8 * dsf0 S - ε := by rw [hρdef]; nlinarith
      linarith
    have h2 : ∑ p ∈ ptsB hM hR q, Real.exp (-((7 / 8 * dsf0 S - ε) * S.dF y.1 p.1)) *
        (divKind (N := N) (S := S) β).blk U s p ≤
        ∑ y' ∈ Fq, Real.exp (-(δ * ω.dist y.1 y'.1)) * (divKind (N := N) (S := S) β).blk U s y' := by
      refine (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_))
        (hb p)).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
          mul_nonneg (Real.exp_pos _).le (hb z))
      calc δ * ω.dist y.1 p.1 ≤ δ * S.dF y.1 p.1 := mul_le_mul_of_nonneg_left (hdist p) hδ0
        _ ≤ (7 / 8 * dsf0 S - ε) * S.dF y.1 p.1 := mul_le_mul_of_nonneg_right hδ1 (S.dF_nonneg _ _)
    refine hz.trans ?_
    rw [List.length_nil, pow_zero, mul_one]
    set Z1 := 2 + 8 * (6 * Cpu S.L * (S.L : ℝ) ^ 5 / (S.L : ℝ) ^ S.mM) with hZ1
    set Z2 := (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) * S.L +
        4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
          Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
          (Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
            257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
              Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))))) * S.L with hZ2
    have hZ10 : 0 ≤ Z1 := by
      have := three_le_Cpu S.L
      have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
      positivity
    have hZ20 : 0 ≤ Z2 := by
      have e7 := (Real.exp_pos (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
      have e8 := (Real.exp_pos (dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
      have hm0 := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
      positivity
    calc Z1 * (divKind (N := N) (S := S) β).blk U s y + Z2 * ∑ p ∈ ptsB hM hR q,
          Real.exp (-((7 / 8 * dsf0 S - ε) * S.dF y.1 p.1)) * (divKind (N := N) (S := S) β).blk U s p
        ≤ Z1 * ∑ y' ∈ Fq, Real.exp (-(δ * ω.dist y.1 y'.1)) * (divKind (N := N) (S := S) β).blk U s y' +
          Z2 * ∑ y' ∈ Fq, Real.exp (-(δ * ω.dist y.1 y'.1)) * (divKind (N := N) (S := S) β).blk U s y' :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hZ10) (mul_le_mul_of_nonneg_left h2 hZ20)
      _ = (Z1 + Z2) * ∑ y' ∈ Fq, Real.exp (-(δ * ω.dist y.1 y'.1)) * (divKind (N := N) (S := S) β).blk U s y' := by
          ring
      _ ≤ Bw * ∑ y' ∈ Fq, Real.exp (-(δ * ω.dist y.1 y'.1)) * (divKind (N := N) (S := S) β).blk U s y' :=
          mul_le_mul_of_nonneg_right hZero hS0
  · rw [rev_first Fact.out hq hc hl] at hy
    have hlen : l.length = m.length + 1 := by
      rw [← List.length_reverse, hl]
      rfl
    have hml : ∀ r ∈ qn :: m, r ∈ q :: l := fun r hr =>
      List.mem_cons_of_mem q (List.mem_reverse.1 (by rw [hl]; exact hr))
    have hfr : ∀ r ∈ m, CubeFrame hM hR hme heM hD U α r := fun r hr => by
      obtain ⟨_, _, _, _, h⟩ := hFr r (hml r (List.mem_cons_of_mem qn hr))
      exact h
    obtain ⟨Vn, hUVn, hDatan, hVTn, -⟩ := hFr qn (hml qn List.mem_cons_self)
    have hp := pos_iii hme heM hD hLT hRM3 U Vn hM₃ hm he hR₀ hC₁ hLip hC₂ hSecond q qn l m hl hfr hUVn hDatan hVTn
      hfq hK1 hW hβ₀ hβ₁ hB hCoef hK0 hK hεdef hρdef hρε hsum s hs y (fun z => ω.dist y.1 z.1)
      (fun z _ => rev_isLow hwide hM₃ hq hc hl y z (hy9 qn hy))
    refine hp.trans ?_
    have hE := (Real.exp_pos (dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
    have hKp1 : 0 ≤ B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B) :=
      add_nonneg hB (mul_nonneg (by positivity) (add_nonneg (mul_nonneg hK0 hE) (mul_nonneg (by norm_num) hB)))
    have hA : 0 ≤ (1 + B + 4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) * (S.L : ℝ) ^ 2 := by
      have := le_max_left 0 (scalarValueCoeff S N (dsf0 S))
      positivity
    have hcJ : 0 ≤ c * ((1 + B + 4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) * (S.L : ℝ) ^ 2) :=
      mul_nonneg hc0 hA
    have hKp0 := mul_nonneg hKp1 hcJ
    have hBc0 : 0 ≤ B * c := mul_nonneg hB hc0
    have hconst : (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
        (B * c) ^ m.length * (c * ((1 + B + 4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) *
          (S.L : ℝ) ^ 2)) ≤ Bw * θ ^ l.length :=
      calc _ = (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
            (c * ((1 + B + 4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) * (S.L : ℝ) ^ 2)) *
            (B * c) ^ m.length := by ring
        _ ≤ Bw * θ * θ ^ m.length :=
          mul_le_mul hPos (pow_le_pow_left₀ hBc0 hθ _) (pow_nonneg hBc0 _) (hKp0.trans hPos)
        _ = Bw * θ ^ l.length := by rw [hlen]; ring
    have hS : ∑ z ∈ ptsB hM hR q, Real.exp (-((ρ - ε) / 2 * ω.dist y.1 z.1)) *
        (divKind (N := N) (S := S) β).blk U s z ≤
        ∑ y' ∈ Fq, Real.exp (-(δ * ω.dist y.1 y'.1)) * (divKind (N := N) (S := S) β).blk U s y' :=
      (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right hδσ (CoreLean.WalkFamilies.RWalk.dist_nonneg _ _ _)))) (hb z)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => mul_nonneg (Real.exp_pos _).le (hb z))
    have hS1 : 0 ≤ ∑ z ∈ ptsB hM hR q, Real.exp (-((ρ - ε) / 2 * ω.dist y.1 z.1)) *
        (divKind (N := N) (S := S) β).blk U s z :=
      Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (hb z)
    have hL0 : 0 ≤ (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
        (B * c) ^ m.length * (c * ((1 + B + 4 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) *
          (S.L : ℝ) ^ 2)) :=
      mul_nonneg (mul_nonneg hKp1 (pow_nonneg hBc0 _)) hcJ
    exact mul_le_mul hconst hS hS1 (hL0.trans hconst)

end CoreLean.WalkFamilies
