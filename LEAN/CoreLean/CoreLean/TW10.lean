module

public import CoreLean.TW9
public import CoreLean.WalkTA9

@[expose] public section

/-! # `lem:transposed-walks`(ii): (W1) for `k ↦ (0, a₀²G'^T_ωk, 0)` on the reversed walks

BALABAN_CORE.tex, proof of `lem:transposed-walks`(ii) (l. 10158–10166). As `transposed_bound` for `(0, a₀G'^T_ωD^*k, 0)`,
with the identity source: a walk of length `0` is the term of `terminal_stage_id`, a walk of positive length that of
`transposed_walk_pos_id`; both carry the factor `a₀a_{j(y)}` of the exponent `1`. The sums over the blocks of the last
cube are compared with those over `enl □ 4` by `sum_ptsB_le_enl`, the rates through the lower bounds of the lengths
of the reversed walks (`rev_isLow_nil`, `rev_isLow`).
* `transposed_bound_id`. -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **(W1) of `lem:transposed-walks`(ii): the bound** of the block norm of a term `(0, a₀²G'^T_ωk, 0)` of the
reversed walk at a configuration with frames of the cubes of the walk. -/
theorem transposed_bound_id (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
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
    (hρε : 0 < 7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)))
    (hsum : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S -
      2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 * S.dF x.1 z.1)) ≤ c)
    (hδ0 : 0 ≤ δ) (hδσ : δ ≤ (7 / 8 * dsf0 S - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2)
    (hθ : B * c ≤ θ)
    (hPos : (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
      (c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) ≤ Bw * θ)
    (hZero : max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
        Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
      (Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
        257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
          Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)))) ≤ Bw)
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hc : List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: l))
    (hFr : ∀ z ∈ q :: l, ∃ V : Config N (SequenceAverages.N0 S),
      (∀ ν x, x ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 →
        x + unit _ ν ∈ tcube S z.1 (cubeC hM hR (q := z)) 5 → U ν x = V ν x) ∧
      RetainedScalarWalkData S hM hR hme heM hD V α ∧ (∀ y : Bp S, VectorBlockTransports S V y 2) ∧
      CubeFrame hM hR hme heM hD U α z)
    (f : Fine → Mat) (y : Bp S)
    (hy : y.1 ∈ enl (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).first.1
      ((scalarWalkRev hD RW (wideDom_univ S) q l hq hc).first.2 + 4)) :
    (divKind (N := N) (S := S) β).blk U (((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 •
          scalarDirichletWalkTLinear hM hR hme heM hD U q l)).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))) f) y ≤
      Bw * θ ^ l.length * WalkLocal.vectorBlockSpacing S y.1 ^ (1 : ℤ) *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S =>
          y'.1 ∈ enl (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).last.1
            ((scalarWalkRev hD RW (wideDom_univ S) q l hq hc).last.2 + 4)),
          Real.exp (-(δ * (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 y'.1)) *
            (sourceKind (N := N) (S := S)).blk U f y' := by
  have hwide := wideDom_univ S
  have hΩ : ∀ x : Fine, S.ef x ∈ (Set.univ : Set (Tor (ellT S.L S.mT))) := fun _ => Set.mem_univ _
  have hds := dsf0_pos S
  have ha0 := SequenceAverages.a0_pos S
  have hv0 : 0 ≤ SequenceAverages.a0 S * aB S y := mul_nonneg ha0.le (aB_pos S y).le
  have hc0 : 0 ≤ c := by
    obtain ⟨y₀⟩ : Nonempty (Bp S) := ⟨y⟩
    exact (Finset.sum_nonneg fun z _ => (Real.exp_pos _).le).trans (hsum y₀)
  have hy9 : ∀ r : Cube S hM hR, y.1 ∈ enl r (0 + 4) → y.1 ∈ enl r 9 := fun r h => by
    have h4 : dist (S.ef y.1) (cubeC hM hR (q := r)) ≤ (((0 + 4 : ℕ) : ℝ) + 1) * sM S r.1 := h
    have := sM_pos (S := S) r.1
    show dist (S.ef y.1) (cubeC hM hR (q := r)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S r.1
    push_cast at h4 ⊢; linarith
  have hS2 : 0 ≤ ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q (0 + 4)),
      Real.exp (-(δ * (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 y'.1)) *
        (sourceKind (N := N) (S := S)).blk U f y' :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le ((sourceKind_isBlockNorm (N := N) (S := S)).nonneg U f z)
  have happly : ((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 •
          scalarDirichletWalkTLinear hM hR hme heM hD U q l)).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))) f =
      ((0 : Form2 N (SequenceAverages.N0 S)),
        (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2 • scalarDirichletWalkTLinear hM hR hme heM hD U q l f,
        (0 : Form1 N (SequenceAverages.N0 S))) := by
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.smul_apply]
  have hsp : WalkLocal.vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := rfl
  rw [rev_last (wideDom_univ S) hq hc, zpow_one, happly, hsp]
  have hnorm : ‖(((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2‖ = SequenceAverages.a0 S ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
  rcases hl : l.reverse with _ | ⟨qn, m⟩
  · have hl0 : l = [] := List.reverse_eq_nil_iff.1 hl
    subst hl0
    rw [rev_first_nil (wideDom_univ S) hq hc] at hy
    rw [walkT_nil_eq hM hR hme heM hD]
    obtain ⟨Vq, hUVq, hDataq, hVTq, -⟩ := hFr q List.mem_cons_self
    have hz := terminal_stage_id hM hR hme heM hD hLT hRM3 U Vq hM₃ hm he hR₀ hwide hΩ hC₁ hLip hC₂ hSecond q
      hUVq hDataq hVTq hβ₀ hβ₁ hKt0 hKt ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) f y
    dsimp only at hz
    rw [hnorm] at hz
    refine hz.trans ?_
    set Z := max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
        Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 96 * (S.L : ℝ) ^ 2 *
      (Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) +
        257 * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
          Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)))) with hZdef
    have hsumle : ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * nrmB S f z ≤
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q (0 + 4)),
          Real.exp (-(δ * (scalarWalkRev hD RW (wideDom_univ S) q [] hq hc).dist y.1 y'.1)) *
            (sourceKind (N := N) (S := S)).blk U f y' := by
      refine le_trans (Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg ?_))
        (nrmB_nonneg _ _)) (sum_ptsB_le_enl hM₃ hq U f
          (fun z => δ * (scalarWalkRev hD RW (wideDom_univ S) q [] hq hc).dist y.1 z.1))
      have hd := rev_isLow_nil (RW := RW) hwide hM₃ hq hc y z (hy9 q hy)
      have hδρ : δ ≤ 7 / 8 * dsf0 S := by
        have : 0 ≤ 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :=
          mul_nonneg zero_le_two (div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) S.RMS_pos.le)
        linarith
      calc δ * (scalarWalkRev hD RW (wideDom_univ S) q [] hq hc).dist y.1 z.1
          ≤ δ * S.dF y.1 z.1 := mul_le_mul_of_nonneg_left hd hδ0
        _ ≤ 7 / 8 * dsf0 S * S.dF y.1 z.1 := mul_le_mul_of_nonneg_right hδρ (S.dF_nonneg _ _)
    have hZ0 : 0 ≤ Z := by
      have e7 := (Real.exp_pos (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
      have h1 : 0 ≤ max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ 4 *
          Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (le_max_left _ _) (by positivity)) (by positivity)) e7
      have h2 : 0 ≤ Kt * (S.L : ℝ) ^ 4 * Real.exp (7 / 8 * dsf0 S * (8 * (S.L : ℝ) ^ 3)) :=
        mul_nonneg (mul_nonneg hKt0 (by positivity)) e7
      exact add_nonneg h1 (mul_nonneg (by positivity) (add_nonneg h2 (mul_nonneg (by norm_num) h1)))
    have hS1 : 0 ≤ ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * nrmB S f z :=
      Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
    calc (SequenceAverages.a0 S)⁻¹ * aB S y * (SequenceAverages.a0 S ^ 2 * Z) *
          ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * nrmB S f z
        = Z * (SequenceAverages.a0 S * aB S y) *
          ∑ z ∈ ptsB hM hR q, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * nrmB S f z := by
          field_simp
      _ ≤ Bw * (SequenceAverages.a0 S * aB S y) *
          ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q (0 + 4)),
            Real.exp (-(δ * (scalarWalkRev hD RW (wideDom_univ S) q [] hq hc).dist y.1 y'.1)) *
              (sourceKind (N := N) (S := S)).blk U f y' :=
          mul_le_mul (mul_le_mul_of_nonneg_right hZero hv0) hsumle hS1
            (mul_nonneg (hZ0.trans hZero) hv0)
      _ = _ := by rw [List.length_nil, pow_zero, mul_one]
  · rw [rev_first (wideDom_univ S) hq hc hl] at hy
    have hlen : l.length = m.length + 1 := by
      rw [← List.length_reverse, hl]
      rfl
    have hml : ∀ r ∈ qn :: m, r ∈ q :: l := fun r hr =>
      List.mem_cons_of_mem q (List.mem_reverse.1 (by rw [hl]; exact hr))
    have hfr : ∀ r ∈ m, CubeFrame hM hR hme heM hD U α r := fun r hr => by
      obtain ⟨_, _, _, _, h⟩ := hFr r (hml r (List.mem_cons_of_mem qn hr))
      exact h
    obtain ⟨Vn, hUVn, hDatan, hVTn, -⟩ := hFr qn (hml qn List.mem_cons_self)
    obtain ⟨-, -, -, -, hfq⟩ := hFr q List.mem_cons_self
    rw [walkT_cons_eq hM hR hme heM hD U q qn l m hl, smul_smul]
    have hp := transposed_walk_pos_id hM hR hme heM hD hLT hRM3 U Vn hM₃ hm he hR₀ hwide hΩ hC₁ hLip hC₂ hSecond
      q qn m hfr hUVn hDatan hVTn hfq hβ₀ hβ₁ hB hCoef hK0 hK hρε hsum l.length f y
      (fun z => (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 z.1)
      (fun z _ => rev_isLow hwide hM₃ hq hc hl y z (hy9 qn hy))
    refine hp.trans ?_
    have hE := (Real.exp_pos (dsf0 S * (8 * (S.L : ℝ) ^ 3))).le
    have hKp1 : 0 ≤ B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B) :=
      add_nonneg hB (mul_nonneg (by positivity) (add_nonneg (mul_nonneg hK0 hE) (mul_nonneg (by norm_num) hB)))
    have hJv : 0 ≤ max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2 :=
      mul_nonneg (le_max_left _ _) (by positivity)
    have hcJ : 0 ≤ c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2) := mul_nonneg hc0 hJv
    have hKp0 : 0 ≤ (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
        (c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) := mul_nonneg hKp1 hcJ
    have hBc0 : 0 ≤ B * c := mul_nonneg hB hc0
    have hconst : (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
        (B * c) ^ m.length * (c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) ≤ Bw * θ ^ l.length :=
      calc _ = (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
            (c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) * (B * c) ^ m.length := by ring
        _ ≤ Bw * θ * θ ^ m.length :=
          mul_le_mul hPos (pow_le_pow_left₀ hBc0 hθ _) (pow_nonneg hBc0 _) (hKp0.trans hPos)
        _ = Bw * θ ^ l.length := by rw [hlen]; ring
    have hS : ∑ z ∈ ptsB hM hR q, Real.exp (-((7 / 8 * dsf0 S -
        2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 *
          (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 z.1)) * nrmB S f z ≤
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q (0 + 4)),
          Real.exp (-(δ * (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 y'.1)) *
            (sourceKind (N := N) (S := S)).blk U f y' := by
      refine le_trans (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right hδσ (CoreLean.WalkFamilies.RWalk.dist_nonneg _ _ _)))) (nrmB_nonneg _ _)) ?_
      exact sum_ptsB_le_enl hM₃ hq U f (fun z => δ * (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 z.1)
    have hS1 : 0 ≤ ∑ z ∈ ptsB hM hR q, Real.exp (-((7 / 8 * dsf0 S -
        2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 *
          (scalarWalkRev hD RW (wideDom_univ S) q l hq hc).dist y.1 z.1)) * nrmB S f z :=
      Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
    have hL0 : 0 ≤ (B + 96 * (S.L : ℝ) ^ 2 * (K * Real.exp (dsf0 S * (8 * (S.L : ℝ) ^ 3)) + 257 * B)) *
        (B * c) ^ m.length * (c * (max 0 (scalarValueCoeff S N (dsf0 S)) * (S.L : ℝ) ^ 2)) :=
      mul_nonneg (mul_nonneg hKp1 (pow_nonneg hBc0 _)) hcJ
    exact mul_le_mul (mul_le_mul_of_nonneg_right hconst hv0) hS hS1
      (mul_nonneg (hL0.trans hconst) hv0)

end CoreLean.WalkFamilies
