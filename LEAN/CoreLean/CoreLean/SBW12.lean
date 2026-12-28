module

public import CoreLean.SBW9
public import CoreLean.SupW11
public import CoreLean.WalkGRemainder

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the block bounds of `𝓘_□` and `𝒬_□`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9933): "`𝓘_□` has the block bound
`(B_sf, -4, δ)` in `□`, and since `‖(Q'^*μ)(x)‖ ≤ 2‖μ(y(x))‖` by Lemma block-average-transports, `𝒬_□` has the block bound
`(2B_sf, -4, δ)` in `□`". In the formalisation `𝓘_□ = h_□C_□h_□E` and `𝒬_□ = Q'^*Eh_□C_□h_□E`, with the projection `E`
onto the data at the points of `𝐁` (`π` there, `‖πX‖ ≤ √N‖X‖`), and the block bounds are taken in `□̃⁴`:
* `bb_comp_right_pt`, `bb_comp_left_pt`: a pointwise map on data with `‖(Pf)(x)‖ ≤ c‖f(x)‖` multiplies the constant by `c`;
* `Qsd_blk_zero`, `bb_comp_left_Qsd`: `Q'^*` on the left turns a bound into data into a bound into sources, constant
  doubled, where the transports of the points of `𝐁` in the set double at most;
* `corner_pt`: `E` is pointwise with `c = √N`;
* `IE_blockBound`, `Q1_blockBound`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Generic

variable {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

open scoped Classical in
/-- A pointwise map of data commutes with the restrictions. -/
lemma pt_rest {P : Op} (hP : ∀ f g x, f x = g x → P f x = P g x) (X : Set Fine) (f : Fine → Mat) :
    P ((pointDataKind (N := N) (S := S)).rest X f) = pointDataKind.rest X (P f) := by
  funext x
  change P (fun z => if z ∈ X then f z else 0) x = if x ∈ X then P f x else 0
  by_cases hx : x ∈ X
  · rw [if_pos hx]
    exact hP _ _ x (by simp [hx])
  · rw [if_neg hx, hP _ 0 x (by simp [hx]), map_zero]
    rfl

open scoped Classical in
/-- **A pointwise map on the right**: `HasBlockBound` of `A` from data gives that of `AP` with the constant times `c`. -/
lemma bb_comp_right_pt {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {κ₂ : ObjKind (N := N) (S := S) E₂} {U : Config N (SequenceAverages.N0 S)} {A : (Fine → Mat) →ₗ[ℂ] E₂}
    {X : Set Fine} {b : ℝ} {p : ℤ} {δ : ℝ} (hA : HasBlockBound pointDataKind κ₂ U A X b p δ) (hb : 0 ≤ b)
    {P : Op} {c : ℝ} (hP : ∀ f g x, f x = g x → P f x = P g x) (hPc : ∀ f x, ‖P f x‖ ≤ c * ‖f x‖) :
    HasBlockBound pointDataKind κ₂ U (A ∘ₗ P) X (c * b) p δ := by
  refine ⟨fun f => ?_, fun f y hy => hA.2.1 (P f) y hy, fun f y hy => ?_⟩
  · change A (P f) = A (P (pointDataKind.rest X f))
    rw [pt_rest hP X f]
    exact hA.1 (P f)
  · refine (hA.2.2 (P f) y hy).trans ?_
    have hs : 0 ≤ b * WalkLocal.vectorBlockSpacing S y.1 ^ p :=
      mul_nonneg hb (zpow_nonneg (WalkLocal.vectorBlockSpacing_pos S y.1).le p)
    have hsum : ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ X),
          Real.exp (-(δ * S.dF y.1 y'.1)) * (pointDataKind (N := N) (S := S)).blk U (P f) y' ≤
        c * ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ X),
          Real.exp (-(δ * S.dF y.1 y'.1)) * (pointDataKind (N := N) (S := S)).blk U f y' := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y' _ => ?_
      have h1 := hPc f y'.1
      have he := (Real.exp_pos (-(δ * S.dF y.1 y'.1))).le
      change Real.exp (-(δ * S.dF y.1 y'.1)) * ‖P f y'.1‖ ≤ c * (Real.exp (-(δ * S.dF y.1 y'.1)) * ‖f y'.1‖)
      nlinarith
    calc _ ≤ b * WalkLocal.vectorBlockSpacing S y.1 ^ p * (c * ∑ y' ∈ Finset.univ.filter
          (fun y' : WalkLocal.Bp S => y'.1 ∈ X), Real.exp (-(δ * S.dF y.1 y'.1)) *
            (pointDataKind (N := N) (S := S)).blk U f y') := mul_le_mul_of_nonneg_left hsum hs
      _ = _ := by ring

open scoped Classical in
/-- **A pointwise map on the left** of an operator into data multiplies the constant by `c`. -/
lemma bb_comp_left_pt {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    {κ₁ : ObjKind (N := N) (S := S) E₁} {U : Config N (SequenceAverages.N0 S)} {A : E₁ →ₗ[ℂ] (Fine → Mat)}
    {X : Set Fine} {b : ℝ} {p : ℤ} {δ : ℝ} (hA : HasBlockBound κ₁ pointDataKind U A X b p δ)
    {P : Op} {c : ℝ} (hc : 0 ≤ c) (hPc : ∀ f x, ‖P f x‖ ≤ c * ‖f x‖) :
    HasBlockBound κ₁ pointDataKind U (P ∘ₗ A) X (c * b) p δ := by
  refine ⟨fun f => ?_, fun f y hy => ?_, fun f y hy => ?_⟩
  · change P (A f) = P (A (κ₁.rest X f))
    rw [← hA.1 f]
  · have h0 := hA.2.1 f y hy
    change ‖A f y.1‖ = 0 at h0
    change ‖P (A f) y.1‖ = 0
    have h1 := hPc (A f) y.1
    rw [h0, mul_zero] at h1
    exact le_antisymm h1 (norm_nonneg _)
  · have h1 := hA.2.2 f y hy
    change ‖A f y.1‖ ≤ _ at h1
    change ‖P (A f) y.1‖ ≤ _
    calc ‖P (A f) y.1‖ ≤ c * ‖A f y.1‖ := hPc _ _
      _ ≤ c * (b * WalkLocal.vectorBlockSpacing S y.1 ^ p * ∑ y' ∈ Finset.univ.filter
          (fun y' : WalkLocal.Bp S => y'.1 ∈ X), Real.exp (-(δ * S.dF y.1 y'.1)) * κ₁.blk U f y') :=
          mul_le_mul_of_nonneg_left h1 hc
      _ = _ := by ring

/-- `Q'^*μ` vanishes on the block of a point where `μ` vanishes. -/
lemma Qsd_blk_zero (U : Config N (SequenceAverages.N0 S)) (μ : Fine → Mat) (y : WalkLocal.Bp S)
    (hμ : μ y.1 = 0) : (sourceKind (N := N) (S := S)).blk U (Qsd S U μ) y = 0 := by
  refine le_antisymm (supSet_le_of _ _ le_rfl fun x hx => ?_) (supSet_nonneg _ _)
  refine (pi_norm_le_iff_of_nonneg le_rfl).2 fun _ => ?_
  rw [Qsd_val, RetainedUnit.bc_eq_of_mem_blockC S y (Finset.mem_coe.1 hx), hμ]
  simp [Ad]

open scoped Classical in
/-- **`Q'^*` on the left** of an operator into data: a block bound into sources with the constant doubled, where the
inverse transports of the points of `𝐁` in `X` at most double the norms. -/
lemma bb_comp_left_Qsd {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    {κ₁ : ObjKind (N := N) (S := S) E₁} {U : Config N (SequenceAverages.N0 S)} {A : E₁ →ₗ[ℂ] (Fine → Mat)}
    {X : Set Fine} {b : ℝ} {p : ℤ} {δ : ℝ} (hA : HasBlockBound κ₁ pointDataKind U A X b p δ)
    (hW : ∀ y : WalkLocal.Bp S, y.1 ∈ X → ∀ x (Z : Mat), ‖Ad (Wf S U y.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    HasBlockBound κ₁ sourceKind U (Qsd S U ∘ₗ A) X (2 * b) p δ := by
  refine ⟨fun f => ?_, fun f y hy => ?_, fun f y hy => ?_⟩
  · change Qsd S U (A f) = Qsd S U (A (κ₁.rest X f))
    rw [← hA.1 f]
  · have h0 := hA.2.1 f y hy
    change ‖A f y.1‖ = 0 at h0
    exact Qsd_blk_zero U (A f) y (norm_eq_zero.1 h0)
  · have h1 := hA.2.2 f y hy
    change ‖A f y.1‖ ≤ _ at h1
    calc (sourceKind (N := N) (S := S)).blk U (Qsd S U (A f)) y ≤ 2 * ‖A f y.1‖ :=
          Qsd_blk_le U (A f) y (hW y hy)
      _ ≤ 2 * (b * WalkLocal.vectorBlockSpacing S y.1 ^ p * ∑ y' ∈ Finset.univ.filter
          (fun y' : WalkLocal.Bp S => y'.1 ∈ X), Real.exp (-(δ * S.dF y.1 y'.1)) * κ₁.blk U f y') :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = _ := by ring

/-- **`E` is pointwise**, with `‖(Ef)(x)‖ ≤ √N‖f(x)‖`. -/
lemma corner_pt {G : GaugeGroup N} (hG : G.LieInput) (D : Set Fine) :
    (∀ f g x, f x = g x → blockSiteCorner hG S D f x = blockSiteCorner hG S D g x) ∧
      ∀ f x, ‖blockSiteCorner hG S D f x‖ ≤ Real.sqrt N * ‖f x‖ := by
  classical
  refine ⟨fun f g x h => by rw [blockSiteCorner_apply, blockSiteCorner_apply, h], fun f x => ?_⟩
  rw [blockSiteCorner_apply]
  split_ifs
  · exact WalkGSeries.norm_piProj_le hG (f x)
  · rw [norm_zero]
    positivity

end Generic

variable {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (SFBounds.WideDom S (S.ef ⁻¹' ΩD))]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "DD" => S.ef ⁻¹' ΩD

open scoped Classical in
/-- **The block bound of `𝓘_□ = h_□C_□h_□E`** in `□̃⁴`, `(N·K·a₀⁴, -4, θ)`, from the kernel bound of `C_□`. -/
theorem IE_blockBound (U : Config N (SequenceAverages.N0 S)) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hlocq : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
          (Pi.single b' Z) b) ≤
          K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z)) :
    HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U
      (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q *
        blockSiteCorner hG S DD : Op)
      (enl q 4) (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4)) (-4) θ := by
  have hI := IL_blockBound hG hM hR hme heM hD U hK hθ q hq hlocq
  have hE := corner_pt (S := S) hG DD
  exact bb_comp_right_pt hI (by have := SequenceAverages.a0_pos S; positivity) hE.1 hE.2

open scoped Classical in
/-- **The block bound of `𝒬_□ = Q'^*Eh_□C_□h_□E`** in `□̃⁴`, `(2N^{3/2}K·a₀⁴, -4, θ)`, as a map from data to sources,
where the inverse transports of the points of `𝐁` in `□̃⁴` at most double the norms. -/
theorem Q1_blockBound (U : Config N (SequenceAverages.N0 S)) {K θ : ℝ} (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hlocq : ∀ hq : (toDomainsDirichlet S hM hR hD).InD q,
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D : Set (Site (SequenceAverages.N0 T)) := scalarCubeDir (S := S) hM hR hme heM hD q
      ∀ (b b' : SequenceIndex.BPt T) (Z : Mat),
        hs (blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
          (Pi.single b' Z) b) ≤
          K * (((S.L : ℝ) ^ (4 * T.toDomSeq.sc (ptOfBP T b))))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs Z))
    (hW : ∀ y : WalkLocal.Bp S, y.1 ∈ enl q 4 → ∀ x (Z : Mat), ‖Ad (Wf S U y.1 x)⁻¹ Z‖ ≤ 2 * ‖Z‖) :
    HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U (Q1op hG hM hR hme heM hD q U)
      (enl q 4) (2 * (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * K * SequenceAverages.a0 S ^ 4)))) (-4) θ := by
  have hIE := IE_blockBound hG hM hR hme heM hD U hK hθ q hq hlocq
  have hE := corner_pt (S := S) hG DD
  have hEI := bb_comp_left_pt hIE (Real.sqrt_nonneg _) hE.2
  have hQ := bb_comp_left_Qsd hEI hW
  have e : ⇑(Q1op hG hM hR hme heM hD q U) =
      ⇑(Qsd S U ∘ₗ (blockSiteCorner hG S DD ∘ₗ
        (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q *
          blockSiteCorner hG S DD : Op))) := by
    funext f
    rw [Q1op_apply]
    simp only [LinearMap.comp_apply, Module.End.mul_apply]
  rw [e]
  exact hQ

end WalkFamilies
end CoreLean

end
