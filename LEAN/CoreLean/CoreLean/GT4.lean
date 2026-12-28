module

public import CoreLean.GT3

@[expose] public section

/-! # `lem:g-walks`: `𝒯⁵_{□,κ} = D_κT₅𝒢_□`, the read-out in the given blocks and the sum against `𝒢_□`

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968), `𝒯⁵_□ ≔ 𝒟T₅𝒢_□`: "its operator on a `0`-form
`g` supported in a block meeting `□_h` is bounded by `…a_{j(y)}^{-1}e^{-2^{-8}δd}‖g‖_∞`; since `𝒢_□` gains `a_j`, the
composition has the exponent `0`". In the identity of `R_G` (`gw_cube`) the term is
`D_κ(πG_q)Q'^*_□((1 − χ)C_□ + χC_□(1 − χ))Q'_□(πG_q)𝒢_□` with no restriction of its output.
* `nrmB_given_of_local`: a local block bound `(b, −1, δ)` on the inputs in the blocks of `inF8` read on a block of the
  given sequence: the site `x` and the centres of its two blocks are at the weighted distance at most `2`
  (`dF_bc_le`, `dF_bcT_le`), which costs `e^{2δ}`.
* `inner_sum_le`, `sum_gwG_le`: the sum over the inner points against the block bound `(b_𝒢, 1, κ)` of `𝒢_□`; the
  spacing `a_{j(y'')}^{-1}` of the read-out and the factor `a₀a_{j(y'')}` of `𝒢_□` leave `a₀`.
* `gwT5op`, `gwT5`, `gwT5_apply`: the term, and its two parts in the form of `T5a_inner`, `T5b_inner`, `T5_outer`
  (`πG_q = G'_□` for links in `G^c`, `Gp_T_eq`; `C_□` on a wide Dirichlet domain `Ω_D`; `𝒢_□J = 1_{inF8}𝒢_□J`, `blkI_inF8_gwG`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities BlockCalc

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- **`C_□` on the sites of the given sequence.** -/
def gwCl {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (q : Cube S hM hR)
    (hq : (toDomainsDirichlet S hM hR hD).InD q) : Op :=
  blockSiteInverse hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (scalarCubeDir (S := S) hM hR hme heM hD q) U

/-- **`T₅ = (πG_q)Q'^*_□((1 − χ)C_□ + χC_□(1 − χ))Q'_□(πG_q)`**, the fifth term of the identity of `R_G`. -/
def gwT5op {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) : Op :=
  let hq' := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hq' hme heM
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let Gq := Gqaop hM hR hme heM hD hq U
  let χ : Op := hmulL (inC hM hR (q := q))
  let Cl : Op := blockSiteInverse hG T Dl U
  let Ql : Op := Qd T U
  let Qsl : Op := Qsd T U
  ((piF0 hG Set.univ : Op) * Gq) * Qsl * ((1 - χ) * Cl + χ * Cl * (1 - χ)) * Ql * ((piF0 hG Set.univ : Op) * Gq)

/-- **`𝒯⁵_{□,κ} = D_κT₅𝒢_□`**, from sources (`1`-forms) to sources. -/
def gwT5 {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) : Forms →ₗ[ℂ] (Fine → Mat) :=
  (DdL true U κ * gwT5op hme heM hD hG U hq) ∘ₗ gwG hG hM hR hme heM hD U q

/-- **The two parts of `𝒯⁵_{□,κ}`** for links in `G^c`, on the inner points of `𝒢_□J`. -/
lemma gwT5_apply (hM3 : 3 ≤ S.mM) {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4)
    (U : Config N (SequenceAverages.N0 S)) (hUc : ∀ μ x, U μ x ∈ G.complexified) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hWT : ∀ y ∈ detB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
        (((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc y) y,
        Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U y x ∈ G.complexified)
    (hKT : IsUnit (CompressedInverse.ckern (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (DeltaS (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq U
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U))))
    (J : Forms) :
    gwT5 hme heM hD hG κ U hq J =
      DdL true U κ (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U
        (QsdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U
          (hmul (fun z => 1 - inC hM hR (q := q) z) (CqX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U
            (QdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U
              (hmul (blkI S (inF8 q)) (gwG hG hM hR hme heM hD U q J)))))))) +
      DdL true U κ (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U
        (QsdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U
          (hmul (inC hM hR (q := q)) (CqX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U
            (hmul (fun z => 1 - inC hM hR (q := q) z)
              (QdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U (GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U
                (hmul (blkI S (inF8 q)) (gwG hG hM hR hme heM hD U q J))))))))) := by
  have hP : ((piF0 hG Set.univ : Op) * Gqaop hM hR hme heM hD hq U) =
      GpX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U :=
    (Gp_T_eq hG hM hR hme heM hD hq U hUc hWT hKT).1.symm
  have hC : gwCl hme heM hD hG U q hq = CqX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U := by
    unfold gwCl; rfl
  have hC' : blockSiteInverse hG (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (scalarCubeDir (S := S) hM hR hme heM hD q) U = CqX hM hR (inD_of_inDdir S hM hR hD hq) hme heM (scalarCubeDir (S := S) hM hR hme heM hD q) hG U := hC
  have e1 : (Qsd (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U : Op) = QsdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U := rfl
  have e2 : (Qd (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) U : Op) = QdT hM hR (inD_of_inDdir S hM hR hD hq) hme heM U := rfl
  have hg := blkI_inF8_gwG hme heM hD hM3 hG U hq J
  unfold gwT5 gwT5op
  dsimp only
  rw [hP, hC', e1, e2]
  simp only [LinearMap.comp_apply, Module.End.mul_apply, LinearMap.add_apply, map_add, one_sub_hmulL]
  conv_lhs => rw [← hg]
  rfl

include hme heM in
omit [NeZero N] in
/-- **A local block bound `(b, −1, δ)` read on a block of the given sequence**: the centre of the local block of a site
is within the weighted distance `4` of the centre of its given block. -/
theorem nrmB_given_of_local {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {Top : (Fine → Mat) → (Fine → Mat)} {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hεT : Real.log (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L /
      ((((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).R *
        (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L ^
          (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).mM : ℕ) : ℝ)) ≤ δ / 2)
    (hT : BB (aB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (dB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (fun f => Top (hmul (blkI S (inF8 q)) f))
      (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM))
      (nrmB (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) Finset.univ
      (Finset.univ.filter fun y' : Bp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) =>
        blkI S (inF8 q) y'.1 ≠ 0) b (-1) δ)
    (f : Fine → Mat) (y : Bp S) :
    nrmB S (Top (hmul (blkI S (inF8 q)) f)) y ≤
      b * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) * Real.exp (2 * δ) *
        ∑ y'' ∈ inF8 q, Real.exp (-(δ / 2 * S.dF y.1 y''.1)) * ((aB S y'')⁻¹ * nrmB S f y'') := by
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hTd
  have hL0 : (0 : ℝ) ≤ T.L := by positivity
  have hS0 : 0 ≤ ∑ y'' ∈ inF8 q, Real.exp (-(δ / 2 * S.dF y.1 y''.1)) * ((aB S y'')⁻¹ * nrmB S f y'') :=
    Finset.sum_nonneg fun y'' _ => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (inv_nonneg.2 (aB_pos S _).le) (nrmB_nonneg _ _))
  refine nrmB_le_of (by positivity) fun x hx => ?_
  have h1 := pt_given_of_local hM hR (inD_of_inDdir S hM hR hD hq) hme heM (inF8_near q) hb hδ hεT hT f x
  refine h1.trans ?_
  have hbx : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
  have hyx : S.dF y.1 x ≤ 2 := by rw [← hbx, S.dF_comm]; exact SFBounds.dF_bc_le S x
  have hxT : S.dF x (bc T.toDomSeq x) ≤ 2 := dF_bcT_le hM hR (inD_of_inDdir S hM hR hD hq) hme heM x
  have hsum : ∑ y'' ∈ inF8 q, Real.exp (-(δ / 2 * S.dF (bc T.toDomSeq x) y''.1)) * ((aB S y'')⁻¹ * nrmB S f y'') ≤
      Real.exp (2 * δ) * ∑ y'' ∈ inF8 q, Real.exp (-(δ / 2 * S.dF y.1 y''.1)) * ((aB S y'')⁻¹ * nrmB S f y'') := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y'' _ => ?_
    have hn : 0 ≤ (aB S y'')⁻¹ * nrmB S f y'' := mul_nonneg (inv_nonneg.2 (aB_pos S _).le) (nrmB_nonneg _ _)
    have htri : S.dF y.1 y''.1 ≤ 4 + S.dF (bc T.toDomSeq x) y''.1 := by
      have h2 := S.dF_triangle y.1 x y''.1
      have h3 := S.dF_triangle x (bc T.toDomSeq x) y''.1
      linarith
    have hE : Real.exp (-(δ / 2 * S.dF (bc T.toDomSeq x) y''.1)) ≤
        Real.exp (2 * δ) * Real.exp (-(δ / 2 * S.dF y.1 y''.1)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    calc Real.exp (-(δ / 2 * S.dF (bc T.toDomSeq x) y''.1)) * ((aB S y'')⁻¹ * nrmB S f y'')
        ≤ (Real.exp (2 * δ) * Real.exp (-(δ / 2 * S.dF y.1 y''.1))) * ((aB S y'')⁻¹ * nrmB S f y'') :=
          mul_le_mul_of_nonneg_right hE hn
      _ = _ := by ring
  calc b * (T.L : ℝ) * ∑ y'' ∈ inF8 q, Real.exp (-(δ / 2 * S.dF (bc T.toDomSeq x) y''.1)) *
        ((aB S y'')⁻¹ * nrmB S f y'')
      ≤ b * (T.L : ℝ) * (Real.exp (2 * δ) * ∑ y'' ∈ inF8 q, Real.exp (-(δ / 2 * S.dF y.1 y''.1)) *
        ((aB S y'')⁻¹ * nrmB S f y'')) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

omit [NeZero N] in
/-- **`Σ_{y''}e^{-rd(y,y'')}e^{-κd(y'',z)} ≤ c e^{-(r/2)d(y,z)}`** for `r ≤ κ`. -/
lemma inner_sum_le (Y : Finset (Bp S)) {r κ cS : ℝ} (hr : 0 ≤ r) (hrκ : r ≤ κ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(r / 2 * dB S y z)) ≤ cS) (y z : Bp S) :
    ∑ y'' ∈ Y, Real.exp (-(r * S.dF y.1 y''.1)) * Real.exp (-(κ * S.dF y''.1 z.1)) ≤
      cS * Real.exp (-(r / 2 * S.dF y.1 z.1)) := by
  calc ∑ y'' ∈ Y, Real.exp (-(r * S.dF y.1 y''.1)) * Real.exp (-(κ * S.dF y''.1 z.1))
      ≤ ∑ y'' ∈ Y, Real.exp (-(r / 2 * S.dF y.1 z.1)) * Real.exp (-(r / 2 * dB S y y'')) := by
        refine Finset.sum_le_sum fun y'' _ => ?_
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h1 := S.dF_triangle y.1 y''.1 z.1
        have h2 := S.dF_nonneg y.1 y''.1
        have h3 := S.dF_nonneg y''.1 z.1
        have h4 : dB S y y'' = S.dF y.1 y''.1 := rfl
        have h5 := mul_nonneg (sub_nonneg.2 hrκ) h3
        have h6 := mul_nonneg hr (sub_nonneg.2 h1)
        rw [h4]
        nlinarith
    _ = Real.exp (-(r / 2 * S.dF y.1 z.1)) * ∑ y'' ∈ Y, Real.exp (-(r / 2 * dB S y y'')) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-(r / 2 * S.dF y.1 z.1)) * cS :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => (Real.exp_pos _).le).trans (hsum y)) (Real.exp_pos _).le
    _ = _ := by ring

open scoped Classical in
/-- **One inner point against the block bound of `𝒢_□`**: `a_{j(y'')}^{-1}‖𝒢_□J‖_{∞,Δ(y'')} ≤
a₀b_𝒢Σ_{z ∈ □̃⁴}e^{-κd(y'',z)}[J]_z`. -/
lemma gwG_term_le {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    {bG κ : ℝ} (hbG : 0 ≤ bG)
    (hGB : HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind U (gwG hG hM hR hme heM hD U q) (enl q 4) bG 1 κ)
    (J : Forms) (y'' : Bp S) :
    (aB S y'')⁻¹ * nrmB S (gwG hG hM hR hme heM hD U q J) y'' ≤
      SequenceAverages.a0 S * bG * ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q 4),
        Real.exp (-(κ * S.dF y''.1 z.1)) * (sourceKind1 (N := N) (S := S)).blk U J z := by
  have hapos := aB_pos S y''
  rw [← sourceKind_blk_eq U]
  by_cases h4 : y''.1 ∈ enl q 4
  · have hb := hGB.2.2 J y'' h4
    have hv : WalkLocal.vectorBlockSpacing S y''.1 ^ (1 : ℤ) = SequenceAverages.a0 S * aB S y'' := by
      rw [zpow_one]; rfl
    rw [hv] at hb
    calc (aB S y'')⁻¹ * (sourceKind (N := N) (S := S)).blk U (gwG hG hM hR hme heM hD U q J) y''
        ≤ (aB S y'')⁻¹ * (bG * (SequenceAverages.a0 S * aB S y'') *
          ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q 4),
            Real.exp (-(κ * S.dF y''.1 z.1)) * (sourceKind1 (N := N) (S := S)).blk U J z) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hapos.le)
      _ = SequenceAverages.a0 S * bG * (∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q 4),
            Real.exp (-(κ * S.dF y''.1 z.1)) * (sourceKind1 (N := N) (S := S)).blk U J z) *
          ((aB S y'')⁻¹ * aB S y'') := by ring
      _ = _ := by rw [inv_mul_cancel₀ hapos.ne', mul_one]
  · rw [hGB.2.1 J y'' h4, mul_zero]
    exact mul_nonneg (mul_nonneg (SequenceAverages.a0_pos S).le hbG) (Finset.sum_nonneg fun z _ =>
      mul_nonneg (Real.exp_pos _).le (by rw [src1_eq]; exact supSet_nonneg _ _))

open scoped Classical in
/-- **The sum over the inner points against the block bound `(b_𝒢, 1, κ)` of `𝒢_□`**:
`Σ_{y'' ∈ inF8}e^{-rd(y,y'')}a_{j(y'')}^{-1}‖𝒢_□J‖_{∞,Δ(y'')} ≤ a₀b_𝒢c Σ_{z ∈ □̃⁴}e^{-(r/2)d(y,z)}[J]_z` for `r ≤ κ`. -/
theorem sum_gwG_le {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    {bG κ r cS : ℝ} (hbG : 0 ≤ bG) (hr : 0 ≤ r) (hrκ : r ≤ κ)
    (hGB : HasBlockBound (sourceKind1 (N := N) (S := S)) sourceKind U (gwG hG hM hR hme heM hD U q) (enl q 4) bG 1 κ)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(r / 2 * dB S y z)) ≤ cS) (J : Forms) (y : Bp S) :
    ∑ y'' ∈ inF8 q, Real.exp (-(r * S.dF y.1 y''.1)) * ((aB S y'')⁻¹ * nrmB S (gwG hG hM hR hme heM hD U q J) y'') ≤
      SequenceAverages.a0 S * bG * cS * ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q 4),
        Real.exp (-(r / 2 * S.dF y.1 z.1)) * (sourceKind1 (N := N) (S := S)).blk U J z := by
  have hbl : ∀ z : Bp S, 0 ≤ (sourceKind1 (N := N) (S := S)).blk U J z := fun z => by
    rw [src1_eq]; exact supSet_nonneg _ _
  calc ∑ y'' ∈ inF8 q, Real.exp (-(r * S.dF y.1 y''.1)) * ((aB S y'')⁻¹ * nrmB S (gwG hG hM hR hme heM hD U q J) y'')
      ≤ ∑ y'' ∈ inF8 q, Real.exp (-(r * S.dF y.1 y''.1)) * (SequenceAverages.a0 S * bG *
          ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q 4),
            Real.exp (-(κ * S.dF y''.1 z.1)) * (sourceKind1 (N := N) (S := S)).blk U J z) :=
        Finset.sum_le_sum fun y'' _ => mul_le_mul_of_nonneg_left
          (gwG_term_le hme heM hD hG U hbG hGB J y'') (Real.exp_pos _).le
    _ = SequenceAverages.a0 S * bG * ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q 4),
          (∑ y'' ∈ inF8 q, Real.exp (-(r * S.dF y.1 y''.1)) * Real.exp (-(κ * S.dF y''.1 z.1))) *
            (sourceKind1 (N := N) (S := S)).blk U J z := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y'' _ => by ring
    _ ≤ SequenceAverages.a0 S * bG * ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl q 4),
          (cS * Real.exp (-(r / 2 * S.dF y.1 z.1))) * (sourceKind1 (N := N) (S := S)).blk U J z :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right
          (inner_sum_le (inF8 q) hr hrκ hsum y z) (hbl z))
          (mul_nonneg (SequenceAverages.a0_pos S).le hbG)
    _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring

end WalkFamilies
end CoreLean

end
