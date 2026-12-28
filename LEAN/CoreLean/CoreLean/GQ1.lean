module

public import CoreLean.FF8
public import CoreLean.WalkProjDiffRho
public import CoreLean.SBW32

@[expose] public section

/-! # `lem:g-walks`: the block bound of `𝒬¹_□ = Q'^*χ_□C_□χ`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): "`𝒬¹_□ ≔ Q'^*χ_□C_□χ`, `(2B_sf, −4, δ)`, in
`□̃¹`", by the local block bound of `C_□` and `‖(Q'^*μ)(x)‖ ≤ 2‖μ(y(x))‖`. Here `χ` is the indicator of `□` (`inC`) and
`χ_□` that of `□̃¹` (`chiC`); `χ_□C_□χ` is `χ₁C_□ψ` of `chiCq_BB` (the kernel bound of the local block inverse carried to
the given sequence), and it reads its argument on `□` and vanishes off `□̃¹`, so it has the block bound
`(√N K_c a₀⁴, −4, θ)` in `□̃⁴`; `Q'^*` doubles the constant (`bb_comp_left_Qsd`).
* `gwQ1A`, `gwQ1`, `gwQ1A_apply`, `gwQ1A_HB`, `gwQ1_HB`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  CompressedInverse Transports BlockCalc

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

/-- **`χ_□C_□χ`**, a map of data. -/
def gwQ1A {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) : Op :=
  chiq hM hR q * blockDirichletLocalInv hM hR hme heM hD hG U q * hmulL (inC hM hR (q := q))

/-- **`𝒬¹_□ = Q'^*χ_□C_□χ`**, from data to sources. -/
def gwQ1 {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR) : Op :=
  Qsd S U * gwQ1A hme heM hD hG U q

lemma gwQ1A_apply {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (f : Fine → Mat) :
    gwQ1A hme heM hD hG U q f = hmul (chiC hM hR (q := q))
      (CqX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (hmul (inC hM hR (q := q)) f)) := by
  have hL : blockDirichletLocalInv hM hR hme heM hD hG U q =
      blockSiteInverse hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (scalarCubeDir (S := S) hM hR hme heM hD q) U := by
    unfold blockDirichletLocalInv; exact dite_eq_left hq
  unfold gwQ1A
  rw [Module.End.mul_apply, Module.End.mul_apply, hL]
  rfl

open scoped Classical in
/-- **The block bound of `χ_□C_□χ` in `□̃⁴`**, `(√N K_c a₀⁴, −4, θ)`, from the kernel bound of the local block inverse. -/
theorem gwQ1A_HB {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {Kc θ : ℝ}
    (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) U 1 (scalarCubeDir (S := S) hM hR hme heM hD q)
          (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc
          (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b)
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b'))) * hs Z)) :
    HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U (gwQ1A hme heM hD hG U q) (enl q 4)
      (Real.sqrt N * Kc * SequenceAverages.a0 S ^ 4) (-4) θ := by
  have hq' := inD_of_inDdir S hM hR hD hq
  have hBB := chiCq_BB hM hR hq' hme heM hG U hKc hθ hloc
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hin4 : ∀ x : Fine, inC hM hR (q := q) x ≠ 0 → x ∈ enl q 4 := fun x hx => by
    have := inC_ne hM hR hx
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast; linarith
  have hchi4 : ∀ x : Fine, chiC hM hR (q := q) x ≠ 0 → x ∈ enl q 4 := fun x hx => by
    have := chiC_near hM hR (q := q) x hx
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
    push_cast; linarith
  refine ⟨fun f => ?_, fun f y hy => ?_, fun f y hy => ?_⟩
  · rw [gwQ1A_apply hme heM hD hG U hq, gwQ1A_apply hme heM hD hG U hq]
    congr 2
    funext x
    change (inC hM hR (q := q) x : ℂ) • f x = (inC hM hR (q := q) x : ℂ) • (if x ∈ enl q 4 then f x else 0)
    by_cases h0 : inC hM hR (q := q) x = 0
    · simp [h0]
    · rw [ite_eq_left (hin4 x h0)]
  · change ‖gwQ1A hme heM hD hG U q f y.1‖ = 0
    have h0 : chiC hM hR (q := q) y.1 = 0 := by
      by_contra h; exact hy (hchi4 y.1 h)
    rw [gwQ1A_apply hme heM hD hG U hq]
    change ‖(chiC hM hR (q := q) y.1 : ℂ) • _‖ = 0
    rw [h0]; simp
  · change ‖gwQ1A hme heM hD hG U q f y.1‖ ≤ Real.sqrt N * Kc * SequenceAverages.a0 S ^ 4 *
      WalkLocal.vectorBlockSpacing S y.1 ^ (-4 : ℤ) *
      ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q 4), Real.exp (-(θ * S.dF y.1 y'.1)) * ‖f y'.1‖
    rw [gwQ1A_apply hme heM hD hG U hq]
    have hspace : aB S y ^ (-4 : ℤ) = SequenceAverages.a0 S ^ 4 * WalkLocal.vectorBlockSpacing S y.1 ^ (-4 : ℤ) := by
      unfold aB WalkLocal.vectorBlockSpacing
      rw [mul_zpow, ← mul_assoc, show SequenceAverages.a0 S ^ 4 * SequenceAverages.a0 S ^ (-4 : ℤ) = 1 by
        rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
        exact mul_inv_cancel₀ (pow_ne_zero 4 ha0.ne'), one_mul]
    have hsum : ∑ z ∈ inF hM hR (q := q), Real.exp (-(θ * dB S y z)) * nrmD S f z ≤
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q 4),
          Real.exp (-(θ * S.dF y.1 y'.1)) * ‖f y'.1‖ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hin4 z.1 (Finset.mem_filter.1 hz).2⟩) fun z _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    have hv := WalkLocal.vectorBlockSpacing_pos S y.1
    have hR0 : 0 ≤ ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q 4),
        Real.exp (-(θ * S.dF y.1 y'.1)) * ‖f y'.1‖ :=
      Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    by_cases hyI : y ∈ chF hM hR (q := q)
    · have h1 := (hBB f y).2 hyI
      change ‖hmul (chiC hM hR (q := q))
        (CqX hM hR hq' hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (hmul (inC hM hR (q := q)) f)) y.1‖ ≤ _ at h1
      calc _ ≤ Real.sqrt N * Kc * aB S y ^ (-4 : ℤ) *
            ∑ z ∈ inF hM hR (q := q), Real.exp (-(θ * dB S y z)) * nrmD S f z := h1
        _ ≤ Real.sqrt N * Kc * aB S y ^ (-4 : ℤ) * ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q 4),
              Real.exp (-(θ * S.dF y.1 y'.1)) * ‖f y'.1‖ :=
          mul_le_mul_of_nonneg_left hsum (by have := aB_pos S y; positivity)
        _ = _ := by rw [hspace]; ring
    · have h0 := (hBB f y).1 hyI
      change ‖hmul (chiC hM hR (q := q))
        (CqX hM hR hq' hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U (hmul (inC hM hR (q := q)) f)) y.1‖ = 0 at h0
      rw [h0]
      positivity

open scoped Classical in
/-- **The block bound of `𝒬¹_□`** in `□̃⁴`, from data to sources, `(2√N K_c a₀⁴, −4, θ)`, where the inverse transports
of the points of `𝐁` in `□̃⁴` at most double the norms. -/
theorem gwQ1_HB {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {Kc θ : ℝ}
    (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) U 1 (scalarCubeDir (S := S) hM hR hme heM hD q)
          (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc
          (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b)
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b'))) * hs Z))
    (hW : ∀ y : WalkLocal.Bp S, y.1 ∈ enl q 4 → ∀ x (Z : Mat), ‖Ad (Wf S U y.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U (gwQ1 hme heM hD hG U q) (enl q 4)
      (2 * (Real.sqrt N * Kc * SequenceAverages.a0 S ^ 4)) (-4) θ :=
  bb_comp_left_Qsd (gwQ1A_HB hme heM hD hG U hKc hθ hq hloc) hW

end WalkFamilies
end CoreLean

end
